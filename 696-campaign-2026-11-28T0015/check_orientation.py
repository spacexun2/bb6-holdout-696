"""Check residue-wall merges and measure the late blank-track orientation."""

from bisect import bisect_left
from collections import Counter
from time import monotonic

from check_reset import checkpoints, same_lane, all_y
from check_trip import ZERO, transduce


def groups(tape):
    zeros = tuple(p for p, bit in enumerate(tape + ZERO * 6) if p and bit == 0)
    j = 0
    result = []
    while j < len(zeros) - 1:
        segment, j = same_lane(zeros, j)
        result.append(segment)
    return result


def type_two(words):
    return any((r[0] - l[-1]) % 3 == 2 for l, r in zip(words, words[1:]))


def synthetic(width=15):
    outcomes = Counter()
    for m in range(1, 1 << width, 2):
        tape = ZERO + bytes((m >> p) & 1 for p in range(width))
        before = groups(tape)
        if before[0][0] < 3 or type_two(before):
            continue
        out, _, f, _, terminator = transduce(tape)
        assert not f and out is not None
        i = next(j for j, segment in enumerate(before) if segment[-1] == terminator-1)
        L, R = before[i:i+2]
        left_lost = i == 0 and L[0] == 3 and all_y(L)
        right_lost = len(R) == 1
        if out[1] == 0:
            out, _, f, _, _ = transduce(out)
            assert not f and out is not None and out[1] == 1
        newly_two = type_two(groups(out))
        assert newly_two == (right_lost and not left_lost), (tape, before, out, terminator)
        outcomes[(left_lost, right_lost, newly_two)] += 1
    print(f"Oriented width-{width} deep synthetic tapes: {sum(outcomes.values())}.")
    print("(left phase vanishes, right phase vanishes, creates a type-2 gap):")
    for key, count in sorted(outcomes.items()):
        print(key, count)


def trajectory(trips=8000):
    start = None
    counts = Counter()
    latest = {}
    right_end_counts = Counter()
    near_turn_max = 0
    shortest = None
    deadline = monotonic() + 90

    def observe(k, steps, tape, lo, hi):
        nonlocal start, near_turn_max, shortest
        if start is None:
            start = lo
        if k < 2113 or tape[lo+1] == 0:
            return
        assert monotonic() < deadline
        widths = (100, 106, 119)
        zeros = tuple(p for p in range(lo+1, hi+2) if tape[p] == 0)
        for width in widths:
            cut = hi-width+1
            defect = next(((u-start, v-start) for u,v in zip(zeros, zeros[1:])
                           if v < cut and (v-u) % 3 == 2), None)
            if defect is None:
                counts[width, "oriented"] += 1
            else:
                counts[width, "type2"] += 1
                latest[width] = (k, steps, defect, hi-start)
        if steps >= 8_803_587:
            assert all(v >= hi-4 or (v-u)%3 != 2 for u,v in zip(zeros,zeros[1:]))
            right_end_counts["late normalized rows with joined orientation"] += 1
            q = tape.index(b"\x00\x00",lo,hi+7)
            if q >= hi-105:
                return
            assert tape.find(b"\x00\x01\x00",lo,q+1) < 0
            j = bisect_left(zeros,q)
            i = j
            while i > 0 and (zeros[i-1]-q) % 3 == 0:
                i -= 1
            if i == 0:
                right_end_counts["first-lane turns"] += 1
                return
            right_end_counts["bulk turns"] += 1
            if zeros[i]-zeros[i-1] != 4:
                return
            right_end_counts["bulk turns with left 111"] += 1
            n = (q-zeros[i])//3 + 1
            shortest = n if shortest is None else min(shortest,n)
            # The first hole-free lane cell reached from either endpoint.
            dr = next((p for p in range(n) if tape[q-3*p] == 1), n)
            dl = next((p for p in range(n) if tape[zeros[i]+3*p] == 1), n)
            assert min(dl,dr) < min(6,n), (k, steps, n, dl, dr)
            near_turn_max = max(near_turn_max, min(dl,dr))

    last = None
    for last in checkpoints(trips, observe):
        pass
    print(f"Blank trajectory: trip {last[0]} completed, step {last[1]:,}.")
    for width in (100,106,119):
        print(f"Excluded suffix {width}: {counts[width,'oriented']} oriented snapshots; "
              f"{counts[width,'type2']} with type 2; latest {latest.get(width)}.")
    print(f"Late turns left of last 106: {dict(sorted(right_end_counts.items()))}.")
    print(f"Shortest tested span: {shortest}; furthest nearest missing hole: {near_turn_max} lane places.")


def matched_endpoint_pair():
    from check_trip import raw
    from late_suffix import later_seed

    tail = bytes(map(int,later_seed()["word"]))
    ring = 3 + (255 << 10)
    outputs = []
    for word in (ring, ring ^ (1<<8)):
        holes = {-82,-79,1,16}
        holes.update(-3*j for j in range(18) if (word>>j)&1)
        tape = bytes(p not in holes for p in range(-82,45)) + tail
        left = -82
        steps = 0
        turns = []
        for _ in range(14):
            turn = left + (tape+ZERO*5).index(b"\x00\x00")
            turns.append(turn)
            if turn == -6:
                mask = tuple(tape[p-left] for p in range(-75,-5,3))
                outputs.append((turns,mask,steps))
                break
            new, n, f, _, stop = transduce(tape)
            assert new is not None and raw(tape) == (new,n,f)
            assert left+stop-1 == turn and all(left+p>45 for p in f)
            tape = new
            steps += n
            left -= 1
    a,b = outputs
    assert a[0] == b[0] == [0,69,-84,123,153,-87,164,-89,166,-91,101,-93,85,-6]
    assert a[1][:6] == b[1][:6] and a[1][-6:] == b[1][-6:]
    assert not any(a[1])
    assert [p for p,bit in zip(range(-75,-5,3),b[1]) if bit] == [-48,-24]
    print("Synthetic endpoint pair with 24 lane places and equal six-cell ends:")
    print("same turns", a[0], "raw steps", a[2], b[2], "missing holes in one row -48, -24")


if __name__ == "__main__":
    synthetic()
    trajectory()
    matched_endpoint_pair()
