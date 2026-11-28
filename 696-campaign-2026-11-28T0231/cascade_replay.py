"""Check a newly formed type-2 seam and classify first token episodes."""

from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from time import monotonic


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0015"
sys.path.insert(0, str(PREVIOUS))
from check_reset import checkpoints, same_lane
from check_trip import parse, raw, transduce
from oriented_suffix import generate_graph


def first_episode(tape, first_f):
    """The distances are given in the old row before the scanner has written."""
    q = first_f-1
    assert tape[q-2:q+1] == b"\0\1\0"
    holes = tuple(i for i in range(q, len(tape)) if not tape[i])
    lane, boundary = same_lane(holes, 0)
    count = 1
    for a, b in zip(lane, lane[1:]):
        if b-a != 3:
            return count, "resolves at missing hole"
        count += 1
    gap = holes[boundary]-lane[-1]
    if gap == 1:
        return count, "F0"
    if gap == 2:
        return count, "turns in B0"
    assert gap >= 4
    return count, "resolves at next wall"


def blank_census():
    census = Counter()
    longest = Counter()
    deadline = monotonic()+45

    def observe(k, steps, tape, lo, hi):
        assert steps <= 35_000_000 and monotonic() < deadline
        row = bytes(tape[lo:hi+8])
        _, _, stop, _, f_reads = parse(row)
        assert stop is not None
        if not f_reads:
            return
        first_f = f_reads[0]
        count, kind = first_episode(row, first_f)
        assert f_reads[:count] == list(range(first_f, first_f+3*count, 3))
        assert kind != "F0"
        scope = "left of last 106" if lo+first_f < hi-105 else "last 106"
        key = scope,kind
        census[key] += 1
        longest[scope] = max(longest[scope], count)

    final = None
    for final in checkpoints(8000, observe):
        pass
    print(f"First-episode census through {final[1]:,} raw steps:")
    print("  classifications:", sorted(census.items()))
    print("  largest F-contact counts:", sorted(longest.items()))


def run_private(tape, head, old_turn, new_first, right_end, power, deadline):
    deep_turns = []
    steps = 0
    while len(deep_turns) <= power+2:
        assert monotonic() < deadline
        result, elapsed, found, atoms, stop = transduce(tape)
        assert (result, elapsed, found) == raw(tape)
        if result is None:
            count, kind = first_episode(tape+b"\0"*6, found[0])
            assert len(deep_turns) == power+1 and count == power and kind == "F0"
            assert tuple(head+x for x in found) == tuple(range(new_first+1,right_end+2,3))
            assert deep_turns[:2] == [old_turn,0]
            assert all(q >= right_end+1 for q in deep_turns[2:])
            return steps+elapsed
        if atoms:
            turn = head+stop-1
            assert not any(head+x <= right_end+1 for x in found)
            deep_turns.append(turn)
        tape = result
        steps += elapsed
        head -= 1
    raise AssertionError("Private cascade did not halt inside its exact step budget")


def private_cascades():
    deadline = monotonic()+55
    tape = bytes(int(x not in {-32,-3,0,4,5,8,18}) for x in range(-32,25))
    steps = run_private(tape, -32, 4, -1, 8, 4, deadline)
    assert steps == 989
    print("Small private initially oriented tape halts at step", steps)
    with redirect_stdout(StringIO()):
        tail = bytes(map(int, generate_graph()[5][0]))
    for power in (8,16,32,64,128,256):
        middle = power//2
        t = power-1
        s = power-middle-2
        right_end = 3*power-4
        following_first = 6*power-6
        cut = following_first+3*(t+10)+3
        head = -4*t-40
        holes = {head,-3,0,*(4+3*j for j in range(middle)),
                 right_end-3*s,right_end,following_first,cut-2}
        tape = bytes(int(x not in holes) for x in range(head,cut))+tail
        steps = run_private(tape, head, 4+3*(middle-1), -1, right_end, power, deadline)
        assert steps < 4_000_000
        if power == 8:
            assert steps == 6259
        print(f"Private power-{power} instance with the late 130-cell tail: {steps:,} steps and {power} F contacts.")


if __name__ == "__main__":
    blank_census()
    private_cascades()
