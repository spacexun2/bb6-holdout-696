"""Independent finite checks of the clipped Rule 102 test in TWO-WALLS.md."""

from dataclasses import dataclass, replace
from pathlib import Path
import re
import sys
from time import monotonic
from unicodedata import category


# Reuse the project's own raw interpreter for the short blank-run check.
PRIOR = Path(__file__).resolve().parents[2] / "696-focus-2026-11-27T2353"
sys.path.insert(0, str(PRIOR))
from discover import RULES, checkpoints


def check_text():
    directory = Path(__file__).resolve().parent
    files = ("TWO-WALLS.md", "check_two_walls.py")
    contents = [(directory / name).read_bytes().decode("utf-8", errors="strict") for name in files]
    for name, source in zip(files, contents):
        assert all(category(char) != "Cc" or char in "\r\n\t" for char in source), name

    note = contents[0]
    math = re.compile(r"\$([^$\r\n]+)\$")
    spans = math.findall(note)
    prose = math.sub("", note)
    assert "$" not in prose and not re.search(r"\\[A-Za-z]+", prose)
    for macro in (r"\alpha", r"\beta", r"\ell", r"\mathbf", r"\cdots", r"\deg"):
        assert any(macro in span for span in spans), macro
    betas = note.count(r"\beta")
    print(f"Strict UTF-8: 2 files, 0 disallowed controls, {len(spans)} inline math spans, {betas} beta macros.")


def rule102(mask):
    return mask ^ (mask << 1)


def leading_run(mask):
    """Consecutive set bits starting at the rightmost pole (exponent zero)."""
    first_zero = (~mask) & (mask + 1)
    return first_zero.bit_length() - 1


def make_ancestor(run, power, odd):
    result = (1 << run) - 1
    for j in range(1, odd, 2):
        result |= ((1 << power) - 1) << (run + j * power)
    return result


def check_algebra():
    count = positive = 0
    for old in range(1, 1 << 11, 2):
        run = leading_run(old)
        current = (rule102(old) ^ 1) >> run
        for age in range(33):
            n = current.bit_length()
            power = n & -n
            predicted = age == power - 1 and old == make_ancestor(run, power, n // power)
            all_y = current == (1 << n) - 1
            assert predicted == all_y, (old, age, current)
            count += 1
            positive += all_y
            current = rule102(current)
    print(f"Clipped lane identities: {count} cases, {positive} all-y outcomes.")


def check_raw_pair():
    """Use the original instructions on two explicitly specified initial tapes."""
    origin = 128
    left, tail = -46, 60
    initial = make_ancestor(2, 4, 3)
    turns = [0, 60, -48, 56, 62, -51, -6]
    results = []
    for old in (initial, initial ^ (1 << 7)):
        zeros = {left, -43, 1, 4, tail - 4}
        zeros.update(-3 * j for j in range(old.bit_length()) if old >> j & 1)
        tape = bytearray(512)
        for p in range(left, tail):
            tape[origin + p] = p not in zeros
        lo = head = origin + left
        state = steps = 0
        for q in turns:
            actual = tape.find(b"\0\0", lo)
            assert actual == origin + q, (actual, q)
            assert tape.find(b"\0\1\0", lo, actual + 1) < 0
            if q == -6:
                break
            for _ in range(1_000):
                action = RULES[2 * state + tape[head]]
                assert action is not None
                tape[head], move, state = action
                head += move
                steps += 1
                if head < lo:
                    assert head == lo - 1 and state == 0
                    lo = head
                    break
            else:
                raise AssertionError("Synthetic trip exceeded 1,000 transitions")
        assert tape[origin - 43:origin - 39] == b"\0\1\1\1"
        assert [p for p in range(-39, -5) if not tape[origin + p] and p % 3] == []
        holes = {p for p in range(-39, -5) if not tape[origin + p]}
        results.append((holes, steps))
    expected = set(range(-39, -5, 3))
    assert results[0][0] == expected
    assert results[1][0] == expected - {-33, -21}
    print(f"Synthetic raw turns: {turns}; ages 3 and 3; raw steps {results[0][1]} and {results[1][1]}.")
    print("Same two walls and same turns; the mutation removes only final holes -33 and -21.")


@dataclass(frozen=True)
class Anchor:
    trip: int
    alpha: int
    a: int
    b: int
    right: int
    old: int
    visits: int = 0


@dataclass(frozen=True)
class Clock:
    trip: int
    left_gap: int
    right_gap: int
    old: int
    visits: int = 0


def blocks(zeros):
    """Bracketed maximal runs of consecutive holes of one residue."""
    begin = 0
    for index in range(1, len(zeros)):
        if (zeros[index] - zeros[begin]) % 3:
            if begin:
                yield zeros[begin - 1], tuple(zeros[begin:index]), index
            begin = index


def to_mask(holes, b):
    return sum(1 << ((b - p) // 3) for p in holes)


def to_holes(mask, b):
    return tuple(b - 3 * j for j in reversed(range(mask.bit_length())) if mask >> j & 1)


def check_blank():
    first = None
    pending_cuts = {}
    pending_clocks = {}
    candidates = []
    bulk_turns = bulk_111_turns = 0
    deadline = monotonic() + 25

    def observe(k, steps, tape, lo, hi):
        nonlocal first, pending_cuts, pending_clocks, bulk_turns, bulk_111_turns
        assert monotonic() < deadline, "Blank-run check time budget"
        if first is None:
            first = lo
        q_index = tape.find(b"\0\0", lo, hi + 3)
        assert q_index >= lo
        turn = q_index - first
        if tape.find(b"\0\1\0", lo, q_index + 1) >= 0:
            pending_cuts = {}
            pending_clocks = {}
            return
        zeros = [p - first for p in range(lo, hi + 5) if not tape[p]]
        following_cuts = {}
        following_clocks = {}
        for alpha, holes, index in blocks(zeros):
            a, b = holes[0], holes[-1]
            right = zeros[index]
            key = alpha, holes, right
            anchor = pending_cuts.get(key)
            clock = pending_clocks.get(key)
            if clock is None:
                clock = Clock(k, a - alpha, right - b, to_mask(holes, b))
            assert a - alpha == clock.left_gap - 3 * clock.visits
            assert right - b == clock.right_gap - 3 * clock.visits
            if turn == b:
                assert right == b + 1
                if alpha - (lo - first) > 20:
                    bulk_turns += 1
                    if a - alpha == 4:
                        bulk_111_turns += 1
                        n = (b - a) // 3 + 1
                        all_y = len(holes) == n
                        power = n & -n
                        target = sum(1 << (j * power) for j in range(n // power))
                        for _ in range(max(0, power - 1 - clock.visits)):
                            target = rule102(target)
                        predicted = clock.visits < power and target == clock.old
                        assert predicted == all_y
                        if all_y:
                            candidates.append((k, n, clock, anchor))
                        if anchor is not None:
                            run = (anchor.b - b) // 3
                            clipped = (
                                anchor.visits == power - 1
                                and anchor.a - alpha == 4 + 3 * power
                                and anchor.right - anchor.b == 3 * (power - run) - 2
                                and 1 <= run <= power - 2
                                and anchor.old == make_ancestor(run, power, n // power)
                            )
                            assert clipped == all_y
                if index + 1 < len(zeros) and (zeros[index + 1] - b) % 3:
                    old = to_mask(holes, b)
                    new = to_holes(rule102(old) ^ 1, b)
                    next_right = zeros[index + 1]
                    following_cuts[(alpha, new, next_right)] = Anchor(k, alpha, a, b, next_right, old)
            elif turn < a - 1 and turn != alpha - 1:
                following_clocks[key] = clock
                if anchor is not None:
                    following_cuts[key] = anchor
            elif turn > b:
                new = to_holes(rule102(to_mask(holes, b)), b)
                next_key = alpha, new, right - 3
                following_clocks[next_key] = replace(clock, visits=clock.visits + 1)
                if anchor is not None:
                    following_cuts[next_key] = replace(anchor, visits=anchor.visits + 1)
        pending_cuts = following_cuts
        pending_clocks = following_clocks

    final = None
    for final in checkpoints(3500, observe):
        pass
    assert final[:2] == (3500, 6_928_470)
    assert [(trip, n) for trip, n, *_ in candidates] == [(92, 4), (108, 4), (1904, 8), (2608, 4), (3403, 8)]
    print(f"Blank run: 3500 trips, 6928470 steps; {bulk_turns} bulk right cuts, {bulk_111_turns} with a left 111 wall.")
    print("Candidate trip, length, clock anchor trip, anchor gaps, anchor hole indices, full passes, previous cut:")
    for trip, n, clock, anchor in candidates:
        original = tuple(j for j in range(clock.old.bit_length()) if clock.old >> j & 1)
        print(f"  {trip:4} {n:2} {clock.trip:4} ({clock.left_gap:2}, {clock.right_gap:2}) "
              f"{str(original):22} {clock.visits:2} {anchor.trip if anchor is not None else 'untracked'}")


if __name__ == "__main__":
    check_text()
    check_algebra()
    check_raw_pair()
    check_blank()
