"""Track the surviving identities of phase blocks through the late raw prefix."""

from collections import Counter
from dataclasses import dataclass
from time import monotonic

from paired_replay import blocks, checkpoints, parse
from trace_wall_roots import expected


ANCHOR = 3966
TRIPS = 8000


@dataclass(frozen=True)
class Source:
    identity: int
    start_trip: int
    start_distance_to_cut: int


def census():
    deadline = monotonic()+65
    active = {}
    next_identity = 0
    prior = None
    last = None
    stats = Counter()
    deep_births = []
    marked = []

    def observe(trip, time, tape, left, high):
        nonlocal active, next_identity, prior
        if trip<ANCHOR or not tape[left+1]:
            return
        assert monotonic()<deadline and time<35_000_000
        cutoff = high-105
        words = blocks(tuple(i for i in range(left+1,high+7) if tape[i] == 0))
        fresh = bytes(tape[left:high+7])
        _, _, stop, _, fs = parse(fresh)
        assert stop is not None
        turn = left+stop-1
        ordinary_until = left+fs[0]-3 if fs else 10**9
        current = {}
        for row in words:
            if row.high >= cutoff:
                break
            if row.holes in active:
                source = active[row.holes]
                stats["propagated group identities"] += 1
            else:
                source = Source(next_identity,trip,row.high-cutoff)
                next_identity += 1
                if prior is None:
                    stats["anchor groups"] += 1
                else:
                    stats["newly resolved group sources"] += 1
                    if row.high < cutoff-24:
                        deep_births.append((trip,time,row.high-cutoff,row.holes[:4]))
            current[row.holes] = source
            stats["tracked group snapshots"] += 1
        if prior is not None:
            old_ids = {s.identity for s in active.values()}
            now_ids = {s.identity for s in current.values()}
            stats["predicted within-lineage successors no longer inside cut"] += len(old_ids-now_ids)
        if turn < cutoff and not fs:
            for i in range(len(words)-2):
                row,right,outside = words[i:i+3]
                if row.high != turn or row.alpha is None:
                    continue
                if outside.holes not in current:
                    continue
                root = current[outside.holes]
                kind = "anchor" if root.start_trip == ANCHOR else "later boundary"
                stats["third-block source at an ordinary bulk turn, "+kind] += 1
        if trip in (6259,7581,7704):
            i = next(j for j,word in enumerate(words) if word.high == turn)
            marked.append((trip, *(current[word.holes] for word in words[i-1:i+2])))
        proposed = {}
        for row in words:
            if row.high >= cutoff:
                break
            if row.high >= ordinary_until:
                break
            pieces, _, _, _ = expected(row,left,turn)
            if pieces:
                assert pieces not in proposed
                proposed[pieces] = current[row.holes]
            else:
                stats["whole old group disappeared"] += 1
                assert row == words[0] or row.alpha == turn
        active = proposed
        prior = trip

    for last in checkpoints(TRIPS,observe):
        pass
    print(f"Tracked surviving block words and order through {last[1]:,} raw steps.")
    for kind,count in sorted(stats.items()):
        print(f"  {kind}: {count}")
    print("New sources beyond the 24-cell entrance margin:",len(deep_births),deep_births[:4])
    print("Prior left, right and exterior sources at each of the three matched replacement geometries:")
    for row in marked:
        print(" ",row)
    return stats


if __name__ == "__main__":
    census()
