"""Bounded replay for the normalized left polynomial and its seam reset."""

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import sys
from time import monotonic


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "696-focus-2026-11-27T2353"))
from discover import checkpoints


ZERO = b"\x00"
PAIR = b"\x00\x00"
ISOLATE = b"\x00\x01\x00"
SYNTHETIC = bytes(int(p not in (0, 4, 7, 10, 11, 29, 32, 35)) for p in range(80))


@dataclass(frozen=True)
class Row:
    trip: int
    steps: int
    left: int
    aligned: tuple
    after: tuple
    ordinary: bool
    turn: int

    @property
    def distance(self):
        return self.aligned[0] - self.left

    @property
    def gap(self):
        return self.after[0] - self.aligned[-1]


def same_lane(zeros, start):
    end = start + 1
    while (zeros[end] - zeros[start]) % 3 == 0:
        end += 1
    return zeros[start:end], end


def mask(positions, anchor):
    return sum(1 << ((anchor - p) // 3) for p in positions)


def all_y(positions):
    return all(b - a == 3 for a, b in zip(positions, positions[1:]))


def observe_rows(trips):
    start = None
    previous = None
    counts = Counter()
    exceptions = []
    deadline = monotonic() + 90

    def observe(trip, steps, tape, lo, hi):
        nonlocal previous, start
        assert monotonic() < deadline
        if start is None:
            start = lo
        if trip == 8:
            assert bytes(tape[lo:lo+12]) == SYNTHETIC[:12]
        if tape[lo+1] == 0:
            return
        zeros = tuple(p-start for p in range(lo+1, hi+8) if tape[p] == 0)
        aligned, j = same_lane(zeros, 0)
        after, j = same_lane(zeros, j)
        q = tape.index(PAIR, lo, hi+8)
        row = Row(trip, steps, lo-start, aligned, after,
                  tape.find(ISOLATE, lo, q+1) < 0, q-start)
        if previous is not None:
            check_pair(previous, row, counts, exceptions)
        previous = row

    last = None
    for last in checkpoints(trips, observe):
        pass
    print(f"Blank trajectory: trip {last[0]} completed, step {last[1]:,}.")
    for k,v in sorted(counts.items()):
        print(f"{k}: {v}")
    print("Seam discarded because its neighboring block was singleton:")
    for exc in exceptions:
        print(exc)


def check_pair(old, new, counts, exceptions):
    if old.gap >= 4:
        a = old.aligned[-1]
        word = mask(old.aligned,a)
        full = word ^ (word << 1)
        if old.distance >= 4:
            expected = full
            assert new.distance == old.distance - 1
            counts["left lane full passes"] += 1
        else:
            assert old.distance == 3
            expected = full ^ (1 << word.bit_length())
            length = 1
            while length < len(old.aligned) and old.aligned[length] - old.aligned[length-1] == 3:
                length += 1
            assert new.distance == 3*length+1
            counts["left lane leading clips"] += 1
        assert new.aligned[-1] == a and mask(new.aligned,a) == expected

        if old.gap == 4:
            assert new.gap == 1
            alignment_lost = new.distance == 3 and all_y(new.aligned)
            alternating = all(q-p == 6 for p,q in zip(old.aligned, old.aligned[1:]))
            assert alignment_lost == (old.distance == 4 and alternating)
            if alignment_lost:
                counts["gap-one birth, left alignment can be lost at next turn"] += 1
        if old.gap == 4 and old.ordinary:
            b = old.after[-1]
            assert old.turn >= b
            rhs = mask(old.after,b)
            rhs = rhs ^ (rhs << 1)
            if old.turn == b:
                rhs ^= 1
                counts["gap-one birth, old trip right-clipped neighbor"] += 1
                assert (len(new.after) == 1) == all_y(old.after)
                if len(new.after) == 1:
                    counts["gap-one birth, right clip leaves singleton"] += 1
            else:
                counts["gap-one birth, old trip fully passed neighbor"] += 1
                assert len(new.after) >= 2
            assert mask(new.after,b) == rhs
    if old.gap == 1:
        left_all_short = old.distance == 3 and all_y(old.aligned)
        if left_all_short:
            counts["left alignment no longer anchored"] += 1
        elif len(old.after) >= 2:
            assert new.after[0] == old.after[1] and new.gap >= 7 and new.gap % 3 == 1
            counts["reset with surviving neighboring hole"] += 1
        else:
            counts["reset deleting singleton neighboring block"] += 1
            exceptions.append((old.trip, old.steps, old.after[0], new.trip, new.gap))


def check_synthetic():
    from check_trip import raw, transduce

    # The real trip-8 row agrees through offset 11, the second zero of its turn.
    # Only the suffix after this turn is chosen synthetically.
    tape = SYNTHETIC
    steps = 0
    rows = []
    for trip in range(28):
        if tape[1]:
            zeros = tuple(i for i, bit in enumerate((tape+ZERO*9)[1:], 1) if bit == 0)
            aligned, j = same_lane(zeros,0)
            after, _ = same_lane(zeros,j)
            record = (trip, steps, mask(aligned,aligned[-1]), aligned[0],
                      after[0]-aligned[-1], (aligned[0]-trip) % 3)
            if record[4] == 1 or trip in (2,18,27):
                rows.append(record)
        out, n, reads, _, _ = transduce(tape)
        assert (out, n, reads) == raw(tape)
        assert out is not None
        tape = out
        steps += n
    assert [row[:5] for row in rows] == [
        (0,0,7,4,1), (2,28,1,3,28), (17,2813,53,3,1),
        (18,2864,15,7,13), (26,4110,255,3,1), (27,4161,104769,38,4),
    ]
    assert all(row[5] == rows[0][5] for row in rows[:-1])
    assert rows[-1][5] != rows[0][5]
    print("Synthetic paper tape, matching the true trip-8 prefix through the turn only:")
    print("(trip, step, aligned polynomial mask, distance, gap, absolute residue)")
    for row in rows:
        print(row)


if __name__ == "__main__":
    observe_rows(8000)
    check_synthetic()
