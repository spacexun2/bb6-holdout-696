"""Recheck bounded pieces of the ancestry computations on the host."""

import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import backwards
import orbit_rank
import pump24


def spans(y):
    expected = {29: (1615, 29), 30: (2351, 30)}
    count = maximum = 0
    for endpoints in backwards.endpoint_hits(y):
        count += 1
        automaton = backwards.producer(endpoints)
        for depth in range(1, 32):
            automaton = backwards.inverse(automaton)
            if not any(automaton.end):
                maximum = max(maximum, depth - 1)
                break
        else:
            raise AssertionError((y, endpoints))
    assert (count, maximum) == expected[y]
    return y, count, maximum


def parameter(q):
    g = pump24.good_language()
    filtered = pump24.good_filter(g)
    a = filtered(pump24.producer((q, q + 5)))
    for depth in range(1, 31):
        a = filtered(pump24.inverse(a))
        if not any(a.end):
            assert q <= 80 and depth == 26
            return q, "empty", depth
    witness = a.witness()
    assert q in (81, 82, 83) and witness is not None
    pump24.raw_check(witness, q, 30, True)
    return q, "witness", witness


def early():
    before = backwards.literal_classes((), 30)
    relevant = []
    assert len(before) == 31 and sum(map(len, before)) == 9
    for trip, families in enumerate(before):
        for endpoints in families:
            y = endpoints[-1]
            if y > 30:
                continue
            ones = {
                x for x in range(y)
                if not ((x == 0) ^ (x in endpoints) ^ (x + 3 in endpoints))
            }
            assert backwards.raw(ones, -1, y)[:2] == ("at", "A")
            relevant.append((trip, endpoints))
    assert len(relevant) == 7
    print("Early blank: all seven relevant endpoint pairs first reach A", relevant)


def rank():
    stripes = orbit_rank.stripes_for(2600)
    for word in range(0, 1 << 12, 2):
        assert orbit_rank.advance(word) == orbit_rank.literal_word(word)
        width = word.bit_length() + 2
        assert orbit_rank.rank(word, width, stripes) == orbit_rank.rank_direct(word, width)
    end, frames, *_ = orbit_rank.run((0, 0, 0, 0), 512, stripes)
    raw_end, raw_frames = orbit_rank.literal_bench((0, 0, 0, 0), 512)
    assert end == raw_end and all(frames[k] == v for k, v in raw_frames.items())
    print("Rank and exact raw trip agree on 2048 inputs; blank raw/macro agree", end)


def rank_controls():
    path = ROOT.parent / "data/trip-4571.bits"
    trip, clock, record, bits = path.read_text(encoding="ascii").split()
    trip, clock, record = map(int, (trip, clock, record))
    assert (trip, clock, record) == (4571, 11647399, 147)
    word = int(bits[::-1], 2)
    for k in range(trip, 5789):
        word, fold, cost = orbit_rank.advance(word)
        assert word is not None
        record = max(record, fold - k)
        clock += cost
    assert (record, clock) == (155, 18485005)
    seed = (5789, clock, record, word)
    stripes = orbit_rank.stripes_for(7900)
    _, actual, ranks, *_ = orbit_rank.run(seed, 7460 - 5789, stripes)
    assert ranks[6018] == (134, 26214399) and ranks[6020] == (134, 27242282)
    controls = [
        (seed, (-29,), 7237, (7236, -26, 167, 28675004)),
        (seed, (-29, -53), 7295, (7294, -26, 167, 29104322)),
        (actual[5856], (-29, -32, -35), 7460, (7460, 167, 30435682)),
    ]
    for start, edits, stop, expected in controls:
        end, frames, ranks, *_ = orbit_rank.run(start, stop - start[0], stripes, edits)
        assert end == expected
        assert (end, frames) == orbit_rank.literal_bench(start, stop, edits)
        assert ranks[6018] == (134, 26214399)
        if len(edits) < 3:
            assert ranks[6020] == (134, 27246378)
        else:
            assert (orbit_rank.next_hole(frames[7458], -47) + 47) % 3 == 2
            assert (orbit_rank.next_hole(frames[7459], -47) + 47) % 3 == 0
        print("Saved-orbit edited control", edits, end, flush=True)
    orbit_rank.fatal_producer_regression(seed, (-29,), (7236, 7190, 7163, 1174, 14, 45))
    orbit_rank.fatal_producer_regression(seed, (-29, -53), (7294, 7281, 7254, 1222, 14, 12))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["span", "q", "early", "rank", "rank-controls", "pump"])
    parser.add_argument("values", nargs="*", type=int)
    args = parser.parse_args()
    if args.case in ("span", "q"):
        check = spans if args.case == "span" else parameter
        for value in args.values:
            print(*check(value), flush=True)
    elif args.case == "early":
        early()
    elif args.case == "rank":
        rank()
    elif args.case == "rank-controls":
        rank_controls()
    else:
        pump24.pump(
            "0101110101011001010110111101110010111101111011100111",
            "1011110111", 84, 82, True, pump24.good_language(), depth=30,
        )


if __name__ == "__main__":
    main()
