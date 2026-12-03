"""Verify the real-scaffold replant and recount the clean parity tests."""

import csv
from itertools import groupby
import json
from pathlib import Path
import re
import sys

RULES = ("1RB", "1LB", "1LC", "0RD", "0LE", "1LA", "0RF", "1RA", "1LE", "0LA", "---", "0RB")
ANCHOR = "related/residue-2026-12-02/anchor/tape-4059.txt"
WIDE = "base/696-campaign-2026-11-28T0015/wide/WideData.lean"
EDGES = "regime/collar-kernel/PROJECTIONS.tsv"


def trip(tape, head, record):
    position, state, fold = head, "A", None
    for cost in range(1, 30_001):
        bit = int(position in tape)
        if (state, bit) == ("B", 0) and fold is None:
            fold = position
        rule = RULES[2 * (ord(state) - ord("A")) + bit]
        assert rule != "---", (state, position)
        (tape.add if rule[0] == "1" else tape.discard)(position)
        position += 1 if rule[1] == "R" else -1
        state = rule[2]
        record = max(record, position)
        if (state, position) == ("A", head - 1):
            return record, fold, cost
    raise AssertionError("Short trip exceeded its budget")


def lanes(tape, head, record):
    holes = (x for x in range(head + 2, record + 1) if x not in tape)
    return [tuple(run) for _, run in groupby(holes, lambda x: x % 3)]


def geometry(blocks):
    return [(b[0], b[-1], len(b) % 2) for b in blocks]


def replant(bits, flips, wide, projections):
    words = re.findall(r'"([01]{119})"', wide)
    assert len(words) == 510
    retained = {(int(row["row"]), int(row["successor"]),
                 int(row["growth"]), int(row["first_B0"]))
                for row in csv.DictReader(projections.splitlines(), delimiter="\t")
                if not row["first_f"] or int(row["first_f"]) > 13}

    def row(tape, record):
        word = "".join("1" if x in tape else "0" for x in range(record - 118, record + 1))
        return words.index(word)

    head, record, step = -4059, 143, 9_224_817
    assert len(bits) == record - head + 1
    tape = {head + i for i, bit in enumerate(bits) if bit == "1"}
    for _ in range(25):
        record, _, cost = trip(tape, head, record)
        step += cost
        head -= 1
    assert (head, record, step) == (-4084, 143, 9_318_536)
    old = lanes(tape, head, record)
    left, target = (set(flips[name]) for name in ("flip_left", "flip_target"))
    for edits, lane in zip((left, target), old):
        assert all(lane[0] < x < lane[-1] and (x - lane[0]) % 3 == 0 for x in edits)
    tape.symmetric_difference_update(left | target)
    altered = lanes(tape, head, record)
    assert geometry(old) == geometry(altered) and old[2:] == altered[2:]
    assert row(tape, record) == 365

    total = 0
    for i in range(21):
        old_record = record
        old_row = row(tape, record)
        blocks = lanes(tape, head, record)
        body = "".join("1" if x in tape else "0" for x in range(head + 2, record + 1))
        assert all(pattern not in body for pattern in ("000", "001110", "0100"))
        assert all((b[0] - a[-1]) % 3 == 1
                   for a, b in zip(blocks, blocks[1:]) if b[0] <= record - 5)
        assert all(
            (len(b) % 2, len(c) % 2, len(d) % 2, b[0] - a[-1], e[0] - d[-1])
            != (0, 0, 1, 1, 1)
            for a, b, c, d, e in zip(blocks, blocks[1:], blocks[2:], blocks[3:], blocks[4:])
            if e[0] <= record - 106
        )
        record, fold, cost = trip(tape, head, record)
        new_row = row(tape, record)
        relative_fold = fold - old_record + 118
        if relative_fold < 0:
            assert (old_row, old_record) == (new_row, record)
        else:
            assert (old_row, new_row, record - old_record, relative_fold) in retained
        assert all(b[0] != fold or len(b) != 1 for b in blocks[1:] if b[0] <= record - 106)
        total += cost
        head -= 1
        if i == 20:
            (b,) = [b for a, b, c in zip(blocks, blocks[1:], blocks[2:])
                    if c[0] == fold and c[0] - b[-1] == 1 and b[0] - a[-1] == 4
                    and len(b) == (b[-1] - b[0]) // 3 + 1 and len(c) > 1]
            assert (len(b), b[0], b[-1], fold) == (136, -2590, -2185, -2184)
            assert (-2593,) in lanes(tape, head, record)
    assert (len(left), len(target), total) == (4, 66, 104_971)
    return dict(ReplantTrip=4084, ReplantLeftFlips=len(left),
                ReplantTargetFlips=len(target), ReplantSteps=total)


def parity():
    def lowbit(n):
        return n & -n

    bound = 96
    passes = terminal = illegal = legal = odd = 0
    for clock in range(1, bound + 1):
        mask = clock - 1
        for width in range(1, bound + 1):
            if (width - 1) & mask:
                continue
            omitted = width
            while omitted & mask:
                omitted += 1
            delay = omitted - width + 1
            budget = clock - delay
            if budget < 0:
                continue
            passes += 1
            odd_root = sum(not (j & mask) for j in range(width)) % 2
            if budget == 0:
                terminal += 1
                assert not odd_root or clock == delay == lowbit(omitted)
                continue
            reset = lowbit(budget)
            residue = omitted % reset
            if not 1 <= residue <= reset - 2:
                illegal += 1
                continue
            legal += 1
            supply = reset - residue
            assert delay <= lowbit(supply)
            if odd_root:
                odd += 1
                assert delay == lowbit(clock) == lowbit(supply)
    assert (passes, terminal, illegal, legal, odd) == (1701, 432, 283, 986, 472)
    return dict(ParityBound=bound, ParityPhasePasses=passes)


def evaluate(evidence, flips):
    bits = (evidence / ANCHOR).read_text(encoding="ascii").strip()
    wide = (evidence / WIDE).read_text(encoding="utf-8")
    projections = (evidence / EDGES).read_text(encoding="ascii")
    return replant(bits, flips, wide, projections) | parity()


if __name__ == "__main__":
    evidence = Path(sys.argv[1])
    flips = json.loads(Path(__file__).with_name("cells.json").read_text(encoding="ascii"))
    print(evaluate(evidence, flips))
