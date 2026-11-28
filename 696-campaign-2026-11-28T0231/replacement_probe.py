"""Bounded check of which exterior replacements an exact right suffix can force."""

from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from time import monotonic


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0015"
sys.path.insert(0, str(PREVIOUS))
from boundary_feed import affine, generate_graph, shallow, source
from boundary_guard import SEED_TRIP
from check_reset import checkpoints


WIDTHS = (9,24,48,64,96,128,192,256,384,512,768,1024,1536,2048,3072,3840)
STATE_CAP = 18000


def first_bad(value, first):
    """Distances increase to the left. A first window hole has distance -first."""
    old = -first
    while value:
        bit = value & -value
        cur = bit.bit_length()
        if (cur-old) % 3 == 2:
            return cur, old, cur-old
        old = cur
        value ^= bit
    return None


def seed(rows, width):
    result = []

    def observe(k, _, tape, lo, hi):
        if k == SEED_TRIP:
            cut = hi-120
            assert cut-width > lo+2
            assert "".join(map(str,tape[cut:hi+1])) == rows[5][0]
            result.append(sum((1-tape[cut-1-j]) << j for j in range(width)))

    for _ in checkpoints(SEED_TRIP, observe):
        pass
    return result[0]


def visit(i, value, width, rows, bitmask):
    if value & (1 << (width-1)):
        yield (i, value ^ (1 << (width-1))), ("fringe",width+1)
    pair = value & (value >> 1)
    if pair:
        distance = pair.bit_length()+1
        yield (i, shallow(value,width,distance)), ("shallow",distance)
    else:
        right = rows[i][0]
        j,g = rows[i][2][0]
        yield (j, affine(value,source(right,i),g) & bitmask), ("active",i)


def search(width, seed_value, rows, overall_deadline):
    deadline = min(overall_deadline, monotonic()+1.5)
    cap = (1 << width)-1
    pending = deque([(5,seed_value)])
    parent = {pending[0]: None}
    firsts = [word.index("0") for word,_,_ in rows]
    assert first_bad(seed_value, firsts[5]) is None
    while pending and len(parent)<STATE_CAP and monotonic()<deadline:
        entry = pending.popleft()
        for target, edge in visit(*entry,width,rows,cap):
            if target in parent:
                continue
            parent[target] = (entry,edge)
            bad = first_bad(target[1], firsts[target[0]])
            if bad is not None:
                history = []
                key = target
                while parent[key] is not None:
                    key,label = parent[key]
                    history.append(label)
                return len(parent), bad, list(reversed(history))
            pending.append(target)
    return len(parent), None, "budget" if pending else "closed"


def main():
    state = monotonic()+40
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    longest = seed(rows, max(WIDTHS))
    for width in WIDTHS:
        assert monotonic()<state
        n,bad,history = search(width,longest & ((1 << width)-1),rows,state)
        if bad:
            print(f"{width} cells: {n} states, new bad gap {bad}, local history {len(history)} visits.")
            print("   ",history[:16],"...",history[-8:])
        else:
            print(f"{width} cells: {n} states, {history}.")


if __name__ == "__main__":
    main()
