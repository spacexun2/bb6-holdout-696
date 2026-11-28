"""Check the joint reset mask and last front-clip gate on a short blank run."""

from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_reset import checkpoints, mask, same_lane, ISOLATE, PAIR
from left_edge import raw


def low_index(word):
    assert word > 0
    return (word & -word).bit_length() - 1


def front_run(word):
    width = word.bit_length()
    return width - (((1 << width) - 1) ^ word).bit_length()


def pascal_mask(clock, width):
    return sum(1 << j for j in range(width) if j & clock == 0)


def template(width, power):
    return sum(1 << j for j in range(width) if j % (2 * power) < power)


def evolve(word, age, width):
    keep = (1 << width) - 1
    word &= keep
    while age:
        shift = age & -age
        word = (word ^ (word << shift)) & keep
        age ^= shift
    return word


@dataclass(frozen=True)
class Row:
    trip: int
    steps: int
    left: int
    on_lane: tuple[int, ...]
    neighbor: tuple[int, ...]
    turn: int
    ordinary: bool

    @property
    def word(self):
        return mask(self.on_lane, self.on_lane[-1])

    @property
    def distance(self):
        return self.on_lane[0] - self.left

    @property
    def gap(self):
        return self.neighbor[0] - self.on_lane[-1]


@dataclass
class Reset:
    old: Row
    right_run: int
    second_hole_gap: int
    word: int
    anchor: int
    protected_width: int
    elapsed: int = 0

    @property
    def clock(self):
        return self.right_run + self.second_hole_gap


def gate(row, current, counts):
    if row.distance != 3 or row.gap <= 1 or row.gap % 3 != 1:
        return
    word = row.word
    width = word.bit_length()
    power = (row.gap - 1) // 3
    run = front_run(word)
    if power != 3 * run - 1 or power & (power - 1):
        return
    counts['clocks'] += 1
    width_ok = (width - run) % (2 * power) == 0
    counts['clocks + width'] += width_ok
    expected = template(width, power) if width_ok else None
    mismatch = low_index(word ^ expected) if width_ok and word != expected else None
    counts['exact template'] += width_ok and mismatch is None
    if current is None:
        return
    cap = min(width, current.protected_width)
    assert current.elapsed == current.clock - power
    old_word = current.word
    needed = pascal_mask(current.clock, cap)
    prefix = (old_word ^ needed) & ((1 << cap) - 1)
    counts['with reset provenance'] += 1
    counts['mask agrees through 2P'] += cap >= 2*power and not (prefix & ((1 << (2*power)) - 1))
    counts['whole protected mask agrees'] += prefix == 0
    if width_ok:
        print(f'Blank candidate trip {row.trip}, step {row.steps}, P={power}, width={width}; '
              f'reset trip {current.old.trip}, r={current.right_run}, s={current.second_hole_gap}, '
              f'protected width={cap}; first bad exponent in H={low_index(prefix) if prefix else None}, '
              f'in gate word={mismatch}.')
        if row.trip == 589:
            assert (power, width, current.clock, low_index(prefix), mismatch) == (2, 81, 6, 7, 7)
            print(f'  H low byte {old_word & 255:02x}, required {needed & 255:02x}; '
                  f'reset neighbor first holes {current.old.neighbor[:2]}.')


def trace_blank():
    origin = None
    previous = None
    current = None
    counts = Counter()

    def observe(trip, steps, tape, lo, hi):
        nonlocal origin, previous, current
        assert steps < 700_000
        if origin is None:
            origin = lo
        if tape[lo+1] == 0:
            return
        zeros = tuple(p-origin for p in range(lo+1, hi+8) if tape[p] == 0)
        left, j = same_lane(zeros, 0)
        neighbor, _ = same_lane(zeros, j)
        q = tape.index(PAIR, lo, hi+8)
        row = Row(trip, steps, lo-origin, left, neighbor, q-origin,
                  tape.find(ISOLATE, lo, q+1) < 0)

        if previous is not None and previous.gap == 1:
            current = None
            if len(previous.neighbor) >= 2:
                r = low_index(previous.word + 1)
                s = (previous.neighbor[1] - previous.neighbor[0]) // 3
                a = previous.on_lane[-1] - 3*r
                if row.on_lane[-1] == a and row.gap == 1 + 3*(r + s):
                    current = Reset(previous, r, s, row.word, a, row.word.bit_length())
        elif current is not None:
            current.elapsed += 1

        if current is not None:
            assert row.on_lane[-1] == current.anchor
            assert row.gap == 1 + 3*(current.clock-current.elapsed)
            cap = min(row.word.bit_length(), current.protected_width)
            keep = (1 << cap) - 1
            assert (row.word & keep) == evolve(current.word, current.elapsed, cap)
            if row.gap == 1:
                mask_ok = (current.word & keep) == pascal_mask(current.clock, cap)
                solid = row.word & (row.word + 1) == 0
                extinction = row.distance == 3 and solid
                counts['completed guarded reset epochs'] += 1
                counts['terminal mask vetoes'] += not mask_ok
                counts['guarded extinctions'] += extinction
                assert not extinction or mask_ok
                if mask_ok:
                    print(f'  Blank terminal mask agrees at trip {row.trip}, d={row.distance}, '
                          f'protected width={cap}, solid={solid}.')

        gate(row, current, counts)
        if current is not None and row.distance == 3 and row.gap > 1:
            current.protected_width = min(current.protected_width, row.word.bit_length())

        if trip in (578, 580, 589, 590, 592, 593):
            print(f'  Blank trace {trip}: step={steps}, d={row.distance}, gap={row.gap}, '
                  f'a={row.on_lane[-1]}, q={row.neighbor[0]}, '
                  f'neighbor rightmost={row.neighbor[-1]}, turn={row.turn}, ordinary={row.ordinary}.')
        previous = row

    for last in checkpoints(1050, observe):
        pass
    assert last[:2] == (1050, 696752)
    assert (counts['clocks'], counts['clocks + width'], counts['exact template']) == (14, 3, 0)
    assert (counts['completed guarded reset epochs'], counts['terminal mask vetoes'],
            counts['guarded extinctions']) == (112, 110, 0)
    print(f'Blank replay through trip {last[0]}, {last[1]} raw transitions.')
    print('Blank counts:', sorted(counts.items()))


def trace_synthetic():
    # Same entire tail and same endpoints, with one change inside the left block.
    for extra in (False, True):
        seed = bytearray([1]*44)
        positions = [0, 3, 12, 15, 24, 27, 34, 37]
        if extra:
            positions.append(18)
        for p in positions:
            seed[p] = 0
        deep = [(seam, seam.edge+reach, start, end)
                for _, start, end, reach, _, _, f_reads, seam in raw(4, seed)
                if seam is not None and not f_reads]
        assert len(deep) == 4
        assert [h for _, h, _, _ in deep[:3]] == [45, 47, 28]
        assert [(s.aligned, s.gap) for s, _, _, _ in deep[:3]] == [(27, 7), (27, 4), (27, 1)]
        successor = deep[3][0]
        assert successor.first == (9 if extra else 31)
        print(f'Synthetic zeros {sorted(positions)}; leading zero after shared turns = {successor.first} '
              f'(lane {successor.first % 3}).')


if __name__ == '__main__':
    trace_synthetic()
    trace_blank()
