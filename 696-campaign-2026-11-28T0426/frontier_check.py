"""Exhaust the raw trip projection on the finite prefixes used by the frontier proof."""

from argparse import ArgumentParser
from collections import Counter
from itertools import groupby
from pathlib import Path
import sys
from time import monotonic


FIRST_ROUND = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0015"
sys.path.insert(0, str(FIRST_ROUND))
from check_trip import TOKEN, raw, transduce


def groups(tape, head, sentinel):
    holes = (p for p in range(head+1,sentinel+1)
             if p-head >= len(tape) or not tape[p-head])
    return [list(parts) for _,parts in groupby(holes, key=lambda p: p%3)]


def flags(blocks):
    return [(right[0]-left[-1] > 1) for left,right in zip(blocks,blocks[1:])]


def check(width, limit_seconds):
    counts = Counter()
    start = monotonic()
    for case in range(1 << (width-3)):
        if case % 4096 == 0:
            assert monotonic()-start < limit_seconds
        tape = bytes([0,1,1] + [(case >> j) & 1 for j in range(width-3)])
        sentinel = width+4
        result,steps,f_reads,atoms,stop = transduce(tape)
        assert raw(tape) == (result,steps,f_reads)
        if result is None:
            counts["F0"] += 1
            continue
        head = -1
        if not result[1]:
            blip = result
            result,extra,more,short_atoms,_ = transduce(blip)
            assert raw(blip) == (result,extra,more)
            assert result is not None and not more and not short_atoms
            head -= 1
        incoming = groups(tape,0,sentinel)
        outgoing = groups(result,head,sentinel)
        assert len(outgoing) <= len(incoming), (case,incoming,outgoing,f_reads)
        if atoms[-1] == TOKEN:
            assert len(outgoing) < len(incoming), (case,incoming,outgoing,f_reads)
            counts["terminal token reduces count"] += 1
        if len(outgoing) < len(incoming):
            counts["strict group loss"] += 1
            continue
        assert [g[0]%3 for g in incoming] == [g[0]%3 for g in outgoing]
        wall = next(k for k,g in enumerate(incoming[:-1]) if g[-1] == stop-1)
        old_flags, new_flags = flags(incoming), flags(outgoing)
        assert old_flags[wall] is False and new_flags[wall] is True
        assert old_flags[wall+1:] == new_flags[wall+1:]
        counts["same count, larger gap key"] += 1
        if f_reads:
            counts["nonstrict count, safe nonterminal tokens"] += 1
    print(f"All {1 << (width-3):,} normalized width-{width} tapes: {dict(counts)}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=21, choices=range(5,22))
    args = parser.parse_args()
    check(args.width,60)
