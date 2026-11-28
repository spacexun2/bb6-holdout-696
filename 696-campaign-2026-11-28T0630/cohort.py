"""Tape geometry for the independently enumerated canonical source."""

from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
SECOND = HERE.parent / "696-campaign-2026-11-28T0231"
sys.path.insert(0, str(SECOND))
from steady_feed import enumeration, generate_graph, main_move


def first_pair(mask, cut):
    pair = mask & (mask >> 1)
    return cut+95-pair.bit_length() if pair else None


def trailing(word):
    return ((word+1) & -(word+1)).bit_length()-1


def leading(word):
    return word.bit_length()-1


def visible_mask(word, endpoint, cut):
    visible = max(0,(endpoint-cut)//3+1)
    return word & ((1 << visible)-1)


def group_in_band(mask, endpoint, cut):
    word = 0
    for p in range(endpoint,cut-1,-1):
        if mask >> (95-(p-cut)) & 1:
            if (endpoint-p)%3:
                break
            word |= 1 << ((endpoint-p)//3)
    assert word & 1
    return word
