"""Check the exact trip transducer and the next-trip ordinary-source criterion."""

import argparse
from collections import Counter
from time import monotonic


TABLE = (
    (1, 1, 1), (1, -1, 1),
    (1, -1, 2), (0, 1, 3),
    (0, -1, 4), (1, -1, 0),
    (0, 1, 5), (1, 1, 0),
    (1, -1, 4), (0, -1, 0),
    None, (0, 1, 1),
)
ONE, ZERO = b"\x01", b"\x00"
TOKEN = 0


def raw(tape):
    """One trip from A on the leading blank. Positions are in the old frame."""
    tape = bytearray(ZERO + tape + ZERO * 5)
    head, state, steps = 1, 0, 0
    f_reads = []
    while head:
        bit = tape[head]
        if state == 5:
            f_reads.append(head - 1)
        instruction = TABLE[2 * state + bit]
        if instruction is None:
            return None, steps, f_reads
        tape[head], shift, state = instruction
        head += shift
        steps += 1
        assert steps <= 15 * len(tape)
    assert state == 0
    return bytes(tape).rstrip(ZERO) or ZERO, steps, f_reads


def parse(tape):
    tape += ZERO * 3
    assert tape[0] == 0
    atoms = []
    f_reads = []
    pos, steps = 1, 1
    while tape[pos]:
        end = tape.index(ZERO, pos)
        length = end - pos
        if length > 1:
            atoms.append(length)
            steps += 3 * length - 3
            pos = end + 1
            continue
        f_reads.append(end + 1)
        if tape[end + 1] == 0:
            return tape, atoms, None, steps + 2, f_reads
        atoms.append(TOKEN)
        steps += 3
        pos = end + 2
    return tape, atoms, pos, steps, f_reads


def transduce(tape):
    tape, atoms, stop, steps, f_reads = parse(tape)
    if stop is None:
        return None, steps, f_reads, atoms, stop
    pieces = [ZERO, ONE if not atoms or atoms[0] == 2 else ZERO]
    for i, atom in enumerate(atoms):
        r = ONE if i + 1 == len(atoms) or atoms[i + 1] == 2 else ZERO
        if atom == TOKEN:
            pieces.extend((ONE * 2, ZERO if r == ONE else ONE))
        elif atom == 2:
            pieces.extend((ONE * 2, r))
        else:
            pieces.extend((ONE * (atom - 3), ZERO, ONE * 2, r))
    pieces.extend((ONE, tape[stop + 1:]))
    return b"".join(pieces).rstrip(ZERO) or ZERO, steps + stop + 1, f_reads, atoms, stop


def predicted_internal_outcome(atoms):
    """First forced event inside the old ordinary rewrite, after any blip."""
    assert TOKEN not in atoms
    i = 1  # the first run's isolated 1, if any, is shielded by the blip
    while i < len(atoms):
        length = atoms[i]
        if length == 3:
            return "wall"
        if length == 4:
            j = i + 1
            while j < len(atoms) and atoms[j] == 5:
                j += 1
            if j < len(atoms) and atoms[j] in (3, 4):
                return "halt" if atoms[j] == 3 else "token-turn"
            i = j
        else:
            i += 1
    return "outside"


def measured_internal_outcome(tape, old_atoms, old_stop):
    shift = 1
    if old_atoms[0] != 2:
        tape, _, f, atoms, stop = transduce(tape)
        assert tape is not None and not f and not atoms and stop == 1
        shift += 1
    _, atoms, stop, _, f = parse(tape)
    last_written = old_stop + shift
    if stop is None:
        return "halt" if f[-1] <= last_written else "outside"
    if stop > last_written:
        return "outside"
    return "token-turn" if atoms and atoms[-1] == TOKEN else "wall"


def exhaust(width):
    counts = Counter()
    for bits in range(1 << width):
        tape = ZERO + bytes((bits >> i) & 1 for i in range(width))
        out, steps, f, atoms, stop = transduce(tape)
        assert (out, steps, f) == raw(tape), tape
        if out is not None and atoms and TOKEN not in atoms:
            predicted = predicted_internal_outcome(atoms)
            measured = measured_internal_outcome(out, atoms, stop)
            assert predicted == measured, (tape, out, atoms, predicted, measured)
            counts[predicted] += 1
    print(f"Raw vs macro, all {1 << width} width-{width} tapes.")
    print("Synthetic previous ordinary trips by internal outcome:", dict(sorted(counts.items())))


def trajectory(trips):
    tape, total, deadline = ZERO, 0, monotonic() + 90
    counts = Counter()
    first = {}
    furthest_f = 0
    min_f = None
    for trip in range(-1, trips):
        out, steps, f, atoms, stop = transduce(tape)
        assert (out, steps, f) == raw(tape), trip
        assert out is not None, (trip, f)
        if f:
            furthest_f = max(furthest_f, max(f))
            min_f = min(f) if min_f is None else min(min_f, min(f))
            counts["trips with F"] += 1
        if atoms and TOKEN not in atoms:
            outcome = predicted_internal_outcome(atoms)
            assert measured_internal_outcome(out, atoms, stop) == outcome, trip
            key = f"ordinary successor {outcome}"
            counts[key] += 1
            first.setdefault(key, (trip, total))
        tape = out
        total += steps
        if total > 45_000_000 or monotonic() > deadline:
            raise TimeoutError((trip, total))
    print(f"Blank replay through trip {trips-1}: {total:,} raw transitions.")
    print("F offsets from the moving left edge:", min_f, furthest_f)
    print("Trajectory counts:", dict(sorted(counts.items())))
    print("First (source trip index, step):", dict(sorted(first.items())))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--width", type=int, choices=range(0, 19), default=15)
    p.add_argument("--trips", type=int, choices=range(0, 8001), default=4000)
    args = p.parse_args()
    exhaust(args.width)
    trajectory(args.trips)
