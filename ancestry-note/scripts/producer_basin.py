"""The exact one-sided #696 D-basin on bounded-cardinality endpoint strata.

Run with stock Python 3.10+. No external data files. A trip is counted only
after it returns to the next fresh A; the last partial trip is not counted.
All enumerated/parameterized producer inputs are synthetic; blank-tape
reachability is unproved. The finite certificate's all-width interpretation
uses the comparison lemma proved in the accompanying report.
"""
from bisect import bisect_left
from collections import Counter
from itertools import product

MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
RAW = tuple(None if row[i:i+3] == "---" else
            (int(row[i]), 1 if row[i+1] == "R" else -1, row[i+2])
            for row in MACHINE.split("_") for i in (0, 3))


def setup(gaps):
    """h=0 by translation. Return y, E and the one-sided tape's holes."""
    assert gaps and all(g >= 3 for g in gaps)
    E = set()
    y = 0
    for g in gaps:
        y += g
        E.add(y)
    holes = {p for p in ({0} ^ E ^ {e-3 for e in E}) if 0 <= p < y}
    holes.add(y)  # a boundary marker; its bit must never be read
    return y, E, holes


def first_arrival(gaps):
    y, _, holes = setup(gaps)
    h = -1
    trips = 0
    # Upper bound from the endpoint-block rank theorem, inclusive of
    # initial shallow normalization. It applies before any finite checking.
    budget = 2 * (1 << (len(gaps) + 1)) + 1
    while trips <= budget:
        ordinary = set()
        ordered = sorted(holes)
        s = h+1                    # first B cell of the next atom
        while True:
            if s == y:
                return "B", trips
            z = ordered[bisect_left(ordered, s)]
            if z == s:             # fold before the wall
                break
            if z == y:             # first arrival at the marker, no read
                return ("D" if z == s+1 else "A"), trips
            if z == s+1:
                if s+2 == y:
                    return "F", trips
                if s+2 in holes:
                    return "F0-left", trips
                s = z+2            # 101 completes
            else:
                ordinary.add(z)
                s = z+1
        kept = {p for p in holes if p > s}
        holes = kept | ({h} ^ {s-1} ^ ordinary ^ {p-3 for p in ordinary})
        h -= 1
        trips += 1
    raise AssertionError("the proven normalized-rank bound failed")


def literal(gaps):
    """Build an all-ordinary full producer, replay it and every later raw step."""
    y, E, expected = setup(gaps)
    f = y+5
    full = set(range(1, f)) - E - {y+4}
    p, q, h = 0, "A", 0
    trips = -1
    while True:
        if trips >= 0 and p == y:
            return q, trips
        bit = int(p in full)
        entry = RAW[2*(ord(q)-65)+bit]
        if entry is None:
            assert trips >= 0 and p < y
            return "F0-left", trips
        w, delta, q = entry
        if w:
            full.add(p)
        else:
            full.discard(p)
        p += delta
        if p == h-1:
            assert q == "A" and p not in full
            h -= 1
            trips += 1
            if trips == 0:
                assert expected == {i for i in range(y+1) if i not in full}
                assert y+1 not in full
            assert trips <= 2*(1 << (len(gaps)+1))+1


def formula(gaps):
    if len(gaps) == 1:
        return "A"
    if len(gaps) == 2:
        return "D" if gaps[1] == 5 else "A"
    b, c = gaps[1:]
    if (b != 5 and c == 5) or (b == 5 and c == 6):
        return "D"
    if b == 5 and c == 4:
        return "F0-left"
    return "A"


def main():
    # 24 > 3*(5+1)+4. Every representative exits by the fifth completed
    # intervening trip. Thus these representatives cover EVERY width in
    # orders 1, 2 and 3 under the comparison lemma.
    for m in (1, 2, 3):
        counts = Counter()
        longest = 0
        for gaps in product(range(3, 25), repeat=m):
            observed = first_arrival(gaps)
            assert literal(gaps) == observed
            assert observed[0] == formula(gaps)
            counts[observed[0]] += 1
            longest = max(longest, observed[1])
        assert (dict(counts), longest) == {1: ({"A":22}, 1),
                2: ({"A":462,"D":22}, 3),
                3: ({"A":10142,"D":484,"F0-left":22}, 5)}[m]
        print("m", m, "classes", sum(counts.values()), "counts",
              sorted(counts.items()), "max_completed_intervening_trips", longest)

    # Each test starts at the actual lane with a legal producer, including
    # arbitrary gap choices within each same-residue run. D is impossible
    # with one run and is determined by the right-run gap SIX test with two.
    inner = [x for n in range(4) for x in product((3,6,9),repeat=n)]
    one = two = 0
    for first in (3,4,7):
        for left in inner:
            prefix = (first,) + left
            assert first_arrival(prefix) == literal(prefix)
            assert first_arrival(prefix)[0] == "A"
            one += 1
            for seam in (4,5,7,8,10,11):
                for right in inner:
                    gs = prefix+(seam,)+right
                    verdict = "D" if seam == 5 and all(g == 6 for g in right) else "A"
                    got = first_arrival(gs)
                    assert literal(gs) == got and got[0] == verdict
                    two += 1
    assert (one,two) == (120,28800)
    print("ordered_residue_run_tests", "one", one, "two", two)

    # A parametrically huge physical coordinate checks the sparse path without
    # asking a literal simulator to traverse it.
    for gs in ((10**80,), (10**80, 5), (10**80, 5, 6), (5, 10**80, 5)):
        assert first_arrival(gs)[0] == formula(gs)

    tail = (3, 4, 7, 10, 4, 4, 4, 4, 5)
    for g, want in ((3, ("F0-left", 17)), (4, ("D", 19))):
        gvec = (g,) + tail
        actual = first_arrival(gvec)
        assert literal(gvec) == actual == want
        print("first_gap_counterexample", gvec, "y", sum(gvec), "outcome", *actual)
    print("Synthetic starts; blank-tape reachability is unproved.")


if __name__ == "__main__":
    main()
