"""Bounded, independent raw-transition audit of the moving left edge of #696."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from time import monotonic


MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
RULE = tuple(
    None if x == "---" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
    for row in MACHINE.split("_") for x in (row[:3], row[3:])
)
A, B, C, D, E, F = range(6)
EDGE = 32
STEP_CAP = 36_000_000
SECONDS = 45
ZERO = b'\0'


def bits(s):
    return ''.join(str(b) for b in s)


@dataclass(frozen=True)
class Seam:
    edge: int
    first: int
    aligned: int
    off_lane: int
    last_long: int | None
    tail: bytes
    delimiter_prediction: tuple[int, ...]

    @property
    def gap(self):
        return self.off_lane - self.aligned


def first_seam(tape, edge, origin):
    if tape[edge + 1] == 0:
        return None
    first = tape.index(ZERO, edge + 1)
    assert first - edge >= 3
    last_long = first if first - edge >= 4 else None
    aligned = first
    while (next_zero := tape.index(ZERO, aligned + 1)) % 3 == first % 3:
        if next_zero - aligned >= 6:
            last_long = next_zero
        aligned = next_zero
    prediction = ()
    if next_zero == aligned + 1:
        r = tape.index(ZERO, next_zero + 1)
        if last_long is None:
            prediction = (r - origin,)
        else:
            survivor = last_long - 3
            while r % 3 == first % 3:
                survivor = r
                r = tape.index(ZERO, r + 1)
            prediction = (survivor - origin, r - origin)
    return Seam(edge-origin, first-origin, aligned-origin, next_zero-origin,
                None if last_long is None else last_long-origin,
                bytes(tape[aligned:aligned+9]), prediction)


class Halt(Exception):
    pass


def raw(trips, seed=b''):
    origin = trips + 32
    tape = bytearray(origin + trips + 4096)
    tape[origin:origin+len(seed)] = seed
    lo = head = origin
    q = steps = 0
    deadline = monotonic() + SECONDS
    for trip in range(-1, trips):
        old = bytes(tape[lo:lo+EDGE+5])
        seam = first_seam(tape, lo, origin)
        start = steps
        furthest = lo
        f_reads = []
        while head >= lo:
            bit = tape[head]
            if q == F:
                f_reads.append((steps, head - lo, bit))
            action = RULE[2*q + bit]
            if action is None:
                raise Halt(trip, steps, head-origin)
            tape[head], delta, q = action
            head += delta
            steps += 1
            furthest = max(furthest, head)
            if steps >= STEP_CAP or (steps & 0x3fff == 0 and monotonic() > deadline):
                raise TimeoutError((trip, steps))
        assert head == lo-1 and q == A and tape[head] == 0
        yield (trip, start, steps, furthest-lo, old, bytes(tape[head:head+EDGE+5]), f_reads, seam)
        lo = head


def isolates(tape):
    return {p for p in range(1, EDGE+1) if tape[p-1:p+2] == b'\0\1\0'}


def audit(trips):
    counts = Counter()
    first = {}
    previous = None
    previous_blip = False
    for trip, start, end, depth, old, new, f_reads, seam in raw(trips):
        assert (seam is None) == (depth == 1)
        counts['trips'] += 1
        counts['blips' if depth == 1 else 'deep'] += 1
        iso = isolates(old)
        born = isolates(new) - {p+1 for p in iso}
        assert not (previous_blip and depth == 1)
        previous_blip = depth == 1
        if seam is not None:
            run = seam.first - seam.edge - 1
            assert (new[1] == 0) == (run >= 3)
            assert all(seam.edge + p >= seam.aligned + 3 for _, p, _ in f_reads)
            if seam.gap == 1:
                assert not f_reads and seam.edge + depth == seam.off_lane
            if seam.gap == 2:
                assert f_reads and seam.edge + f_reads[0][1] == seam.off_lane + 1
            if seam.gap in (2, 5):
                print('first seam', trip, start, 'edge/first/aligned/off-lane',
                      seam.edge, seam.first, seam.aligned, seam.off_lane, 'gap', seam.gap)
            if previous is not None:
                old_trip, s = previous
                label = check_transition(old_trip, s, trip, seam, f_reads)
                counts[label] += 1
                if seam.aligned - seam.edge < s.aligned - s.edge:
                    counts['margin decreased'] += 1
            previous = trip, seam
        for key, active in (
            ('isolates', bool(iso)),
            ('blip-with-isolate', depth == 1 and bool(iso)),
            ('deep-with-isolate', depth > 1 and bool(iso)),
            ('born-on-blip', depth == 1 and bool(born)),
            ('born-on-deep', depth > 1 and bool(born)),
            ('born-at-first-run', 2 in born),
            ('born-beyond-first-run', any(p != 2 for p in born)),
            ('F-near-left', any(p <= EDGE for _, p, _ in f_reads)),
            ('all-F', bool(f_reads)),
        ):
            if active:
                counts[key] += 1
                first.setdefault(key, (trip, start, depth, sorted(iso), sorted(born), f_reads,
                                       bits(old[:EDGE]), bits(new[:EDGE])))
        if trip < 16 or (depth > 1 and iso) or any(p != 2 for p in born):
            print('row', trip, start, depth, sorted(iso), sorted(born), f_reads,
                  bits(old[:EDGE]), bits(new[:EDGE]))
    print('final', trip, end)
    print('counts', sorted(counts.items()))
    for key, witness in first.items():
        print('first', key, witness)


def check_transition(old_trip, old, trip, new, f_reads):
    witness = (old_trip, old, trip, new)
    run = old.first - old.edge - 1
    assert trip - old_trip == (2 if run >= 3 else 1), witness
    if run >= 3:
        assert new.first == old.first - 3, witness
    if old.gap >= 4:
        assert new.first % 3 == old.first % 3, witness
        assert new.aligned == old.aligned and new.off_lane == old.off_lane - 3, witness
        if old.gap == 5:
            assert new.tail[:4] == b'\0\1\0\1', witness
            assert f_reads[0][2] == 1, witness
        return 'shrinks to delimiter' if old.gap == 4 else (
            'shrinks to safe first F' if old.gap == 5 else 'shrinks and remains ordinary')
    if old.gap == 2:
        assert new.first % 3 == old.first % 3, witness
        assert new.aligned >= old.aligned and new.off_lane > old.off_lane + 1, witness
        return 'successful first token clears the seam'
    assert old.gap == 1, witness
    if old.last_long is None:
        assert (new.first,) == old.delimiter_prediction, witness
        return 'delimiter clears whole aligned block'
    assert new.first % 3 == old.first % 3, witness
    assert (new.aligned, new.off_lane) == old.delimiter_prediction, witness
    return 'delimiter exposes a later seam'


def synthetic():
    # All starts are private test configurations. These rows do not count toward the blank audit.
    for label, text in [('delimiter next', '011110111100'),
                        ('Y3 next', '0111101111011100')]:
        rows = []
        try:
            for trip, start, _, _, old, new, f_reads, _ in raw(2, bytes(map(int, text))):
                rows.append((trip, start, bits(old[:16]), bits(new[:16]), f_reads))
        except Halt as e:
            trip, step, address = e.args
            assert label == 'Y3 next' and (trip, address) == (1, 11)
            halt = step, address
        else:
            assert label == 'delimiter next' and rows[-1][4] == [(46, 10, 1)]
            halt = None
        print('synthetic', label, text, rows, 'F0', halt)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--trips', type=int, choices=range(1, 8001), default=4000,
                        metavar='1..8000')
    parser.add_argument('--synthetic', action='store_true')
    args = parser.parse_args()
    if args.synthetic:
        synthetic()
    else:
        audit(args.trips)
