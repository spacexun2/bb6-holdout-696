"""Small independent checks for the all-y lemma and the boundary forcing."""
from collections import defaultdict
from itertools import islice
import json
from pathlib import Path

from discover import checkpoints


def sweep(word):
    return word ^ (word << 1)


def factor(word):
    """Return v and H with word = (1+X)^v H, where H(1)=1."""
    v = 0
    while word.bit_count() % 2 == 0:
        quotient = 0
        remainder = word
        while remainder > 1:
            lead = 1 << (remainder.bit_length() - 2)
            quotient ^= lead
            remainder ^= sweep(lead)
        assert remainder == 0
        word = quotient
        v += 1
    return v, word


def predicts_all_y(initial, age):
    v, core = factor(initial)
    power = v + age + 1
    if power & (power - 1):
        return False
    if core == 1:
        return True
    m = (core.bit_length() - 1) // power + 1
    if m % 2 == 0:
        return False
    target = sum(1 << (power * j) for j in range(m))
    return core == target


def verify_polynomials():
    checked = activations = 0
    for initial in range(1, 1 << 11, 2):
        current = initial
        for age in range(65):
            all_y = current == (1 << current.bit_length()) - 1
            assert all_y == predicts_all_y(initial, age), (initial, age)
            checked += 1
            activations += all_y
            current = sweep(current)
    print(f"Untruncated one-lane checks: {checked}; all-y at {activations}.")


def turn_shape(cells):
    zeros = [p for p, bit in enumerate(cells) if bit == 0]
    qindex = next(i for i, (a, b) in enumerate(zip(zeros, zeros[1:])) if b == a + 1)
    q = zeros[qindex]
    segment = [q]
    for previous in reversed(zeros[:qindex]):
        if (q - previous) % 3:
            all_y = all(b - a == 3 for b, a in zip(segment, segment[1:]))
            left_wall = segment[-1] - previous == 4
            return q, len(segment) if all_y and left_wall and previous > 20 else 0
        segment.append(previous)
    return q, 0


def verify_raw():
    here = Path(__file__).resolve().parent
    certificate = json.loads((here / "edge-data.json").read_text(encoding="utf-8"))
    phase = {row["window"]: i for i, row in enumerate(certificate["entries"])}
    previous = None
    ordinary_trips = ordinary_cells = 0
    by_phase = defaultdict(list)
    candidates = []
    offsets = (*range(-511, -99), *range(12))

    def observe(k, steps, tape, lo, hi):
        nonlocal previous, ordinary_trips, ordinary_cells
        cells = bytes(tape[lo:hi+7])
        window = "".join(map(str, tape[hi-99:hi+1])) if hi - lo >= 99 else ""
        if previous is not None:
            old_k, old_step, old_hi, old_phase, old_cells, old_turn = previous
            if b"\x00\x01\x00" not in old_cells[:old_turn+1]:
                # The physical suffix 110 substituted after the first 00.
                read_for_sweep = old_cells[:old_turn+1] + bytes([1, 1, 0])
                for p, (a, b) in enumerate(zip(read_for_sweep, read_for_sweep[3:])):
                    assert cells[1+p] == 1 ^ a ^ b, (old_k, p)
                assert cells[old_turn+2] == 1, old_k
                assert cells[old_turn+3:len(old_cells)+1] == old_cells[old_turn+2:], old_k
                ordinary_trips += 1
                ordinary_cells += old_turn + 1
            if old_phase is not None:
                # The next left edge is exactly one cell to the left. Use the old
                # left edge as origin for both arrays in the forcing calculation.
                old_width = len(old_cells) - 7
                addresses = [old_width + d if d < 0 else d for d in offsets]
                residual = tuple((1 ^ cells[1+p]) ^ old_cells[p] ^ old_cells[p+3]
                                 for p in addresses)
                by_phase[old_phase].append((old_k, old_step, old_hi, old_turn, residual))
        q, length = turn_shape(cells)
        if length:
            candidates.append((k, steps, length, hi-lo-q))
        previous = (k, steps, hi, phase.get(window), cells, q)

    last = None
    for last in checkpoints(3500, observe):
        pass
    assert last is not None
    expected = [92, 108, 1904, 2608, 3403]
    assert [k for k, *_ in candidates] == expected, candidates
    print("Bulk turn candidates (trip, starting step, length, distance to right high):")
    for row in candidates:
        print(row)
    print("Raw final trip, step, left edge, right high:", last[:4])
    print(f"Ordinary turn formulas: {ordinary_trips} trips, {ordinary_cells} updated cells before the first 00.")

    # Require equal phase and equal physical high in two real snapshots.
    for i, rows in sorted(by_phase.items()):
        for first, second in islice(zip(rows, rows[1:]), 100):
            if first[2] != second[2] or first[4] == second[4]:
                continue
            p = next(p for p in range(len(first[4])) if first[4][p] != second[4][p])
            print("Same right phase and high, different residual:")
            reference = "right high" if offsets[p] < 0 else "left edge"
            print(f"phase={i}, offset={offsets[p]} from {reference}, trips={first[0]},{second[0]}")
            print(f"raw starting steps={first[1]},{second[1]}")
            print(f"turn offsets={first[3]},{second[3]}; forcing={first[4][p]},{second[4][p]}")
            return
    raise AssertionError("No forcing witness found within budget")


if __name__ == "__main__":
    verify_polynomials()
    verify_raw()
