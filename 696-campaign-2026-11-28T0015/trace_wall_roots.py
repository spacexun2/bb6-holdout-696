"""Bounded ancestry census of candidate wall cuts, following exact bit sets forward."""

from collections import Counter
from dataclasses import dataclass, replace
from time import monotonic

from check_reset import checkpoints, mask, same_lane
from check_trip import parse, ZERO
from check_linear import factor
from cyclic_signature import rotate, summary


@dataclass(frozen=True)
class Block:
    holes: tuple[int, ...]
    alpha: int | None
    beta: int

    @property
    def low(self):
        return self.holes[0]

    @property
    def high(self):
        return self.holes[-1]

    @property
    def gaps(self):
        low = self.low - self.alpha if self.alpha is not None else None
        return low, self.beta - self.high


@dataclass(frozen=True)
class Root:
    trip: int
    source: str
    gaps: tuple
    passes: int = 0
    left_clip: tuple[int,int,int,int,int,int] | None = None
    right_clip: tuple[int,int,int] | None = None
    prior_clip_epoch: tuple[str,int,tuple[int,...] | None] | None = None


def blocks(zeros):
    result = []
    i = 0
    while i + 1 < len(zeros):
        holes, j = same_lane(zeros,i)
        result.append(Block(holes, zeros[i-1] if i else None, zeros[j]))
        i = j
    return result


def shifted(holes):
    return set(holes).symmetric_difference(p-3 for p in holes)


def right_run(points):
    n = 1
    for a,b in zip(reversed(points[:-1]), reversed(points[1:])):
        if b-a != 3:
            break
        n += 1
    return n


def advanced_word(word, visits):
    """Apply (1+X)^visits using characteristic-two doubling."""
    p = 1
    while visits:
        if visits & 1:
            word ^= word<<p
        visits >>= 1
        p <<= 1
    return word


def two_cut_valuation(span, clip, prior):
    if clip is None or prior is None or prior[2] is None:
        return None
    r, _, _, parity, _, old_age = clip
    source, _, details = prior
    if parity:
        return None
    if source == "right cut" and r == old_age == details[0] == 1:
        power = span & -span
        odd = span // power
        return power - 2 + ((odd // 2) % 2), details[1]
    if source == "left cut" and r >= 2 and r == old_age == (r & -r) and details[2] % 2:
        return 1, details[4]
    return None


def check_composed_valuations():
    checked = 0
    for power in (2, 4, 8, 16, 32):
        for odd in range(1, 16, 2):
            span = power * odd
            solid = sum(1 << (power*j) for j in range(odd))
            r = 1
            old = (1 << (span-r)) ^ solid
            age, quotient = factor(old)
            assert age == 1
            old_plus = (quotient << 1) ^ 1
            assert factor(old_plus)[0] - 1 == power - 2 + ((odd // 2) % 2)
            checked += 1
            for r in (2, 4, 8, 16):
                if r >= power:
                    break
                old = (1 << (span-r)) ^ solid
                age, quotient = factor(old)
                assert age == r
                d = (span-r) | 1
                assert factor((1 << d) ^ quotient)[0] == 1
                checked += 1
    print("Checked composed valuation formulas on", checked, "exact polynomial quotients.")


def expected(block, left, turn):
    """Predict its own positions. The caller compares both actual neighbors."""
    if turn < block.low - 1:
        return block.holes, "shallow", block.alpha, block.beta
    if turn == block.low - 1:
        return block.holes[1:], "left cut", None, None
    if turn < block.high:
        # Same-lane holes cannot form a 00 strictly inside this block.
        return (), "untracked", None, None
    holes = shifted(block.holes)
    if block.low-left == 3:
        # The old marker clips the leading extension of the first block.
        holes.discard(left)
    if turn == block.high:
        holes.remove(block.high)
        return tuple(sorted(holes)), "right cut", None, None
    edges = block.alpha, block.beta-3
    kind = "leading clip" if block.low-left == 3 else "full pass"
    return tuple(sorted(holes)), kind, *edges


def census():
    deadline = monotonic() + 90
    origin = None
    old = None
    counts = Counter()
    possible = Counter()
    full_valuation = Counter()
    previous_valuation = Counter()
    remaining_rows = []
    projected = Counter()
    predicted_examples = {}
    viewed = set()
    example = {}
    max_pass = {}

    def observe(k, steps, tape, lo, hi):
        nonlocal old, origin
        if k < 3966 or tape[lo+1] == 0:
            return
        assert monotonic() < deadline
        if origin is None:
            origin = lo + 3967  # on the blank run, trip 3966 begins at -3967
        left = lo-origin
        cut = hi-origin-105
        fresh = bytes(tape[lo:hi+7])
        _, _, stop, _, f_reads = parse(fresh)
        assert stop is not None
        turn = left+stop-1
        zeros = tuple(p-origin for p in range(lo+1,hi+7) if tape[p] == 0)
        now = blocks(zeros)
        prediction = {}
        if old is not None:
            old_left, old_turn, old_rows = old
            for j,(b,root) in enumerate(old_rows):
                proposed, event, alpha, beta = expected(b,old_left,old_turn)
                if proposed:
                    assert proposed not in prediction
                    clip = None
                    right_clip = None
                    if event == "left cut":
                        assert j and len(b.holes) >= 2
                        l = old_rows[j-1][0]
                        r = right_run(l.holes)
                        s = (b.holes[1]-b.holes[0])//3
                        d = (b.high-b.low)//3
                        v,_ = factor(mask(b.holes,b.high))
                        clip = r,s,d,len(b.holes)%2,v,root.passes
                    elif event == "right cut":
                        v,_ = factor(mask(b.holes,b.high))
                        right_clip = right_run(b.holes),v,root.passes
                    prediction[proposed] = (event,alpha,beta,root,clip,right_clip)
        combined = []
        for b in now:
            if b.holes not in prediction:
                source = "late seed" if old is None else "new or affected outside modeled block"
                root = Root(k,source,b.gaps)
            else:
                event,alpha,beta,parent,clip,rclip = prediction[b.holes]
                if event in ("shallow","full pass") and (alpha,beta)==(b.alpha,b.beta):
                    root = replace(parent, passes=parent.passes+(event=="full pass"))
                else:
                    source = "neighbor change" if event in ("shallow","full pass") else event
                    prior = (parent.source,parent.trip,parent.right_clip or parent.left_clip) if clip else None
                    root = Root(k,source,b.gaps,left_clip=clip,right_clip=rclip,prior_clip_epoch=prior)
            combined.append((b,root))
            dl, dr = b.gaps
            if b.high < cut and dl is not None and dl-dr == 3 and dr%3 == 1:
                key = root.trip,b.high
                if key not in viewed:
                    viewed.add(key)
                    t = (dr-1)//3
                    word = mask(b.holes,b.high)
                    n = word.bit_length()+t
                    desired = (1<<n)-1
                    signature = summary(word,9)
                    for _ in range((t-1)%63+1 if t else 0):
                        signature ^= rotate(signature,9,1)
                    projected["possible geometry"] += 1
                    if signature == summary(desired,9):
                        projected["matching cyclic signature"] += 1
                        exact = advanced_word(word,t) == desired
                        projected["matching full virtual word"] += int(exact)
                        label = root.source,exact
                        predicted_examples.setdefault(label,(k,steps,b.high,t,n,root))
            if turn < cut and turn == b.high and b.gaps == (4,1):
                assert not any(left+p <= turn+1 for p in f_reads)
                counts[root.source] += 1
                example.setdefault(root.source, (k,steps,root))
                max_pass[root.source] = max(max_pass.get(root.source,-1),root.passes)
                assert root.gaps[0] is not None and root.gaps[0]-root.gaps[1] == 3
                assert root.gaps[1] == 1+3*root.passes
                n = (b.high-b.low)//3 + 1
                P = n & -n
                previous_ok = True
                if root.source == "left cut":
                    r,s,d,parity,previous,age = root.left_clip
                    assert root.passes == r+s-1 and n == d+r
                    assert root.gaps[1] == 3*(r+s)-2
                    ok = P >= r+s and (P == r+s) == (parity == 0)
                    if parity == 0:
                        previous_ok = previous == (r & -r)
                        assert age <= previous
                elif root.source == "right cut":
                    ok = root.passes == P-1
                    r,previous,age = root.right_clip
                    assert age <= previous
                    previous_ok = 1 <= r <= P-2 and previous == (r & -r)-1
                else:
                    ok = P > root.passes
                possible[root.source] += int(ok)
                if ok:
                    v, _ = factor(mask(b.holes,b.high))
                    if v == P-1:
                        full_valuation[root.source] += 1
                        previous_valuation[root.source] += int(previous_ok)
                        if previous_ok:
                            comparison = two_cut_valuation(n, root.left_clip, root.prior_clip_epoch)
                            remaining_rows.append((k,steps,n,root.source,root.trip,root.left_clip,root.prior_clip_epoch,comparison))
        old = left,turn,combined

    check = None
    for check in checkpoints(8000,observe):
        pass
    assert sum(counts.values()) == 424
    print("Raw trajectory through step", check[1], "candidate bulk turns after the late anchor", sum(counts.values()))
    counts = sorted(counts.items())
    for source,n in counts:
        print(source, n, "max age", max_pass[source], "pass valuation gate", possible[source],
              "exact valuation match", full_valuation[source],
              "also passes previous valuation", previous_valuation[source], "first", example[source])
    print("Distinct projected epochs before the next possible intervention:", dict(sorted(projected.items())))
    print("Pass the single-cut valuation tests (trip, step, span, origin, origin trip, left clip details, prior epoch, composed required/actual):")
    for row in remaining_rows:
        print(row)
    assert len(remaining_rows) == 6
    assert all(row[-1] is not None and row[-1][0] != row[-1][1] for row in remaining_rows)
    print("All six are rejected by the two-cut valuation formulas.")
    for label,example in sorted(predicted_examples.items()):
        print("Projected match",label,example)


if __name__ == "__main__":
    check_composed_valuations()
    census()
