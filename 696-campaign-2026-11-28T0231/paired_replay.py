"""Verify the simultaneous root and stable three-wall equations on #696."""

from collections import Counter
from dataclasses import dataclass, replace
from pathlib import Path
import sys
from time import monotonic


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0015"
sys.path.insert(0, str(PREVIOUS))
from check_reset import checkpoints, mask
from check_trip import parse
from cyclic_signature import rotate, summary
from trace_wall_roots import advanced_word, blocks, factor, right_run
from composed_clips import right_then_left


def tick(sig, n):
    for _ in range((n-1) % 63 + 1 if n else 0):
        sig ^= rotate(sig, 9, 1)
    return sig


def match(word, n):
    span = word.bit_length() + n
    return tick(summary(word, 9), n) == summary((1 << span) - 1, 9)


@dataclass(frozen=True)
class Epoch:
    alpha: int
    left_end: int
    right_end: int
    beta: int
    left_word: int
    right_word: int
    clocks: tuple[int, int, int]
    before_left_word: int
    age: int = 0

    def threats(self):
        left, center, right = self.clocks
        return (left == center+1 and center <= right and match(self.left_word, center),
                center == right+1 and right < left and match(self.right_word, right))


def clock(distance):
    assert distance > 0 and distance % 3 == 1
    return (distance-1) // 3


def born(left, right):
    """Build both sides from the same center cut on the earlier row."""
    assert left.alpha is not None and left.beta == right.low == left.high+1
    raw_left = mask(left.holes, left.high)
    raw_right = mask(right.holes, right.high)
    r = right_run(left.holes)
    s = (right.holes[1]-right.low) // 3
    d = raw_right.bit_length()-1
    left_word = (raw_left ^ (raw_left << 1) ^ 1) >> r
    right_word = raw_right ^ (1 << d)
    predicted_l = rotate(tick(summary(raw_left, 9), 1) ^ 1, 9, -r)
    predicted_r = summary(raw_right, 9) ^ (1 << (d % 9))
    assert summary(left_word, 9) == predicted_l
    assert summary(right_word, 9) == predicted_r
    assert left_word.bit_count() % 2 == 1
    assert raw_right.bit_count() % 2 != right_word.bit_count() % 2
    return Epoch(left.alpha, left.high-3*r, right.high, right.beta, left_word, right_word,
                 (clock(left.low-left.alpha)-1, r+s, clock(right.beta-right.high)), raw_left)


def check_pair(root, left, right):
    n = root.age
    assert left.high == root.left_end and right.high == root.right_end
    assert left.alpha == root.alpha and left.beta == right.low
    assert right.alpha == left.high and right.beta == root.beta-3*n
    assert mask(left.holes, left.high) == advanced_word(root.left_word, n)
    assert mask(right.holes, right.high) == advanced_word(root.right_word, n)
    gaps = left.low-left.alpha, right.low-left.high, right.beta-right.high
    assert tuple(map(clock, gaps)) == tuple(c-n for c in root.clocks)


def screen_right_repeat(root, right, exterior, trip, steps, cut, stats, near):
    """Screen an uninterrupted second right cut that could leave a singleton."""
    assert exterior.low == right.beta
    if len(exterior.holes) == 1:
        stats["replacement loses old lane"] += 1
        return
    stats["replacement stays in lane"] += 1
    if right.high >= cut-96 and exterior.holes[1] >= cut-96:
        stats["right-first replacements within tracked 96 exterior cells"] += 1
    a,c,b = root.clocks
    u = right_run(right.holes)
    w = (exterior.holes[1]-exterior.low) // 3
    P = c-b-1
    if a < c:
        return
    stats["right-repeat enough left clock"] += 1
    if u+w != P-1:
        return
    stats["right-repeat matching replacement geometry"] += 1
    old = mask(right.holes,right.high)
    wanted = (u & -u)-1
    measured = factor(old)[0]
    near.append((trip,steps,a,c,b,u,w,P,wanted,measured,right.high-cut,exterior.holes[1]-cut))
    if P < 4 or P & (P-1):
        return
    stats["right-repeat replacement geometry and dyadic clock"] += 1
    if measured != wanted:
        return
    assert b <= wanted
    stats["right-repeat also exact older valuation"] += 1
    word = (old ^ (old << 1) ^ 1) >> u
    if match(word, P-1):
        stats["right-repeat also nine-bit signature match"] += 1
        if advanced_word(word,P-1) == (1 << (word.bit_length()+P-1))-1:
            stats["right-repeat full packed candidate"] += 1


def census():
    deadline = monotonic()+60
    tracked = {}
    stats = Counter()
    near = []

    def observe(k, steps, tape, lo, hi):
        nonlocal tracked
        if k < 3966 or not tape[lo+1]:
            return
        assert monotonic() < deadline and steps <= 35_000_000
        _, _, stop, _, f_reads = parse(bytes(tape[lo:hi+7]))
        assert stop is not None
        q = lo+stop-1
        ordinary = tape[q] == 0 and not f_reads
        first_f = lo+f_reads[0] if f_reads else None
        zeros = tuple(p for p in range(lo+1, hi+7) if tape[p] == 0)
        whole = blocks(zeros)
        indexed = {block.high: block for block in whole}
        starting = {block.low: block for block in whole}
        next_tracked = {}
        for key, root in tracked.items():
            l, r = map(indexed.__getitem__, key)
            check_pair(root, l, r)
            if first_f is not None and first_f <= r.beta+1:
                stats["interruption by token"] += 1
                continue
            if q < root.alpha-1:
                next_tracked[key] = root
                stats["shallow stutters"] += 1
                continue
            if q == root.alpha-1:
                stats["left marker deleted"] += 1
                continue
            if q in (root.alpha, l.high, r.high):
                which = (root.alpha,l.high,r.high).index(q)
                assert root.age == min(root.clocks)
                assert which == root.clocks.index(root.age)
                stats[("left","center","right")[which] + " wins"] += 1
                if which == 0 and root.age == 0:
                    observed = root.left_word ^ (1 << (root.left_word.bit_length()-1))
                    predicted, _, _ = right_then_left(root.before_left_word)
                    assert observed == predicted
                    stats["exact zero-age right-then-left cuts"] += 1
                if which == 2:
                    screen_right_repeat(root, r, starting[r.beta], k, steps, hi-120, stats, near)
                continue
            assert q >= r.beta and root.age < min(root.clocks)
            next_tracked[key] = replace(root, age=root.age+1)
            stats["complete passes"] += 1
        # The affected right endpoint and both outer markers stay inside the
        # protected bulk in all activated roots of this finite census.
        if ordinary:
            for l, r in zip(whole, whole[1:]):
                if l.high != q or r.low != q+1 or len(r.holes) < 2 or l.alpha is None:
                    continue
                if r.beta >= hi-105 or (l.low-l.alpha) % 3 != 1 or (r.beta-r.high) % 3 != 1:
                    continue
                assert l.low-l.alpha >= 4
                root = born(l, r)
                key = root.left_end, root.right_end
                assert key not in next_tracked
                next_tracked[key] = root
                stats["roots"] += 1
                c_match, r_match = root.threats()
                stats["birth center signature matches"] += int(c_match)
                stats["birth right signature matches"] += int(r_match)
        tracked = next_tracked

    final = None
    for final in checkpoints(8000, observe):
        pass
    print(f"Blank run through {final[1]:,} steps:")
    for key in ("replacement loses old lane", "right-repeat matching replacement geometry",
                "right-repeat replacement geometry and dyadic clock", "right-repeat also exact older valuation",
                "right-repeat also nine-bit signature match", "right-repeat full packed candidate"):
        stats.setdefault(key,0)
    for key,count in sorted(stats.items()):
        print(f"{key}: {count}")
    print("Matching geometry (trip, step, a, c, b, u, w, P, required/observed valuation, old turn and new marker relative to cut):")
    for case in near:
        print(" ",case)
    print(f"Unresolved guard epochs at budget end: {len(tracked)}")
    return stats


if __name__ == "__main__":
    census()
