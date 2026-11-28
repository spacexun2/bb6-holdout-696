"""Enumerate the recurrent 121-cell window joined to nine exterior cells."""

import argparse
from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from time import monotonic

from boundary_feed import affine, checkpoints, generate_graph, shallow, source
from check_trip import ZERO, transduce


WIDTH = 9
MASK = (1 << WIDTH) - 1
SEED_TRIP = 4058
SEED_STEP = 9_224_817
SAMPLE_TRIPS = 8000


def read_band(tape, cut):
    return sum((1 - tape[cut-1-j]) << j for j in range(WIDTH))


def check_macro_seed(word, step, head, high, expected):
    tape = ZERO
    found_step = found_head = found_high = 0
    for _ in range(-1, SEED_TRIP):
        tape, elapsed, _, _, stop = transduce(tape)
        assert tape is not None and stop is not None
        found_high = max(found_high, found_head + stop)
        found_head -= 1
        found_step += elapsed
    assert (found_step, found_head, found_high) == (step, head, high)
    cut = high - 120 - head
    padded = tape + ZERO * 121
    assert "".join(map(str, padded[cut:cut+121])) == word
    assert read_band(padded, cut) == expected


def anchor(rows, deadline):
    index = {word: i for i, (word, _, _) in enumerate(rows)}
    found = []

    def observe(trip, step, tape, lo, hi):
        assert monotonic() < deadline
        if trip < 3966:
            return
        cut = hi - 120
        phase = index["".join(map(str, tape[cut:hi+1]))]
        if phase >= 5:
            assert (trip, step, phase) == (SEED_TRIP, SEED_STEP, 5)
            found.append((phase, read_band(tape, cut)))

    limit = 4200
    for _ in checkpoints(limit, observe):
        if found:
            assert found[0] == (5, 2), found[0]
            return found[0]
    raise AssertionError("No recurrent seed before the trip budget")


def holes(value):
    return [d for d in range(1, WIDTH + 1) if value & (1 << (d - 1))]


def oriented(value, first):
    marks = [-first, *holes(value)]
    return all((b - a) % 3 != 2 for a, b in zip(marks, marks[1:]))


def potential_export(value):
    """At vertex 12, the clipped block ends in the hole at cut + 1."""
    u = 0
    for d in holes(value):
        point = d + 1
        if point == u + 3:
            u = point
        else:
            return point == u + 4
    return u + 4 > WIDTH + 1  # The possible predecessor is outside the band.


def successors(i, value, rows):
    if value & (1 << (WIDTH - 1)):
        yield i, value ^ (1 << (WIDTH - 1))
    adjacent = (value & (value >> 1)).bit_length()
    if adjacent:
        yield i, shallow(value, WIDTH, adjacent + 1)
    else:
        assert i != 12 or not potential_export(value)
        right, _, moves = rows[i]
        next_i, growth = moves[0]  # The recurrent active map is entrant-independent.
        yield next_i, affine(value, source(right, i), growth) & MASK


def graph():
    deadline = monotonic() + 20
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    seed = anchor(rows, deadline)
    pending = deque([seed])
    seen = {seed}
    count = 0
    phase12 = []
    while pending:
        assert monotonic() < deadline and len(seen) <= 128
        i, value = pending.popleft()
        assert oriented(value, rows[i][0].index("0"))
        if i == 12 and not (value & (value >> 1)):
            phase12.append(value)
        for target in successors(i, value, rows):
            j, v = target
            assert oriented(v, rows[j][0].index("0"))
            count += 1
            if target not in seen:
                seen.add(target)
                pending.append(target)
    assert len(seen) == 60
    print(f"Recurrent seed at step 9224817: {seed}")
    print(f"Checked {len(seen)} joint rows and {count} non-stutter edges.")
    print("Vertex 12 without an earlier visible pair:", sorted(phase12))
    return sorted(seen)


def replay(states):
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    index = {word: i for i, (word, _, _) in enumerate(rows)}
    deadline = monotonic() + 40
    previous = None
    origin = None
    count = 0

    def observe(trip, step, tape, lo, hi):
        nonlocal previous, origin, count
        if trip == -1:
            origin = lo
        if trip < SEED_TRIP:
            return
        assert monotonic() < deadline
        cut = hi - 120
        word = "".join(map(str, tape[cut:hi+1]))
        state = index[word], read_band(tape, cut)
        assert state in states
        if previous is None:
            check_macro_seed(word, step, lo-origin, hi-origin, state[1])
        else:
            assert state == previous or state in successors(*previous, rows)
        previous = state
        count += 1

    for _ in checkpoints(SAMPLE_TRIPS, observe):
        pass
    print(f"Raw and macro seed agree. Checked {count} recurrent starts and {count-1} actual steps of the band model.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    states = graph()
    if args.replay:
        replay(set(states))
    if args.lean:
        data = ",\n".join("  " + ", ".join(f"({i},{v})" for i, v in states[k:k+6])
                           for k in range(0, len(states), 6))
        args.lean.write_text(
            "-- Generated by boundary_guard.py.\nnamespace Holdout696.Wide\n\n"
            "def exteriorStates : List (Nat × Nat) := [\n" + data +
            "\n]\n\nend Holdout696.Wide\n", encoding="utf-8")
