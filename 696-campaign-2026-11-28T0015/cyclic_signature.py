"""Test exact Rule 102 summaries that survive endpoint re-anchoring."""

from bisect import bisect_left
from collections import Counter
from itertools import combinations
from time import monotonic

from check_reset import checkpoints, mask


def summary(word, width):
    cell_mask = (1 << width)-1
    s = 0
    while word:
        s ^= word & cell_mask
        word >>= width
    return s


def rotate(s, width, shift):
    shift %= width
    return ((s << shift) | (s >> (width-shift))) & ((1<<width)-1)


def lowest_degree(word):
    return (word & -word).bit_length()-1


def algebra():
    count = 0
    for old in range(1,1<<11,2):
        full = old ^ (old<<1)
        lead = full ^ (1 << old.bit_length())
        right = full ^ 1
        rebase = lowest_degree(right)
        for width in (3,5,7,9,11,15,17,31):
            s0 = summary(old,width)
            s1 = s0 ^ rotate(s0,width,1)
            assert s1 == summary(full,width)
            assert s1 ^ (1 << (old.bit_length()%width)) == summary(lead,width)
            assert rotate(s1^1,width,-rebase) == summary(right>>rebase,width)
            count += 1
    print("Exact full/leading/right-cut summary identities tested:",count)


def sample():
    latest = None
    origin = None
    deadline = monotonic()+90
    words = []

    def observe(k,steps,tape,lo,hi):
        nonlocal origin
        if origin is None:
            origin=lo
        if k<3966 or not tape[lo+1]:
            return
        assert monotonic()<deadline
        Q=tape.index(b"\0\0",lo,hi+7)
        if Q>=hi-105:
            return
        holes=[p for p in range(lo+1,Q+1) if not tape[p]]
        j=bisect_left(holes,Q)
        i=j
        while i and (holes[i-1]-Q)%3==0:
            i-=1
        if not i or holes[i]-holes[i-1]!=4:
            return
        g=mask(holes[i:j+1],Q)
        n=g.bit_length()
        delta=g ^ ((1<<n)-1)
        assert delta
        words.append((delta,k,steps,n))

    for latest in checkpoints(8000,observe):
        pass
    assert len(words)==424
    widths=range(2,33)
    collisions={d:{k for delta,k,_,_ in words if summary(delta,d)==0} for d in widths}
    ranked=sorted((len(collisions[d]),d) for d in widths)
    print(f"Late track through raw step {latest[1]}; tested {len(words)} wall-clock candidates.")
    print("Widths 2..12, candidate counts not rejected by checksum:")
    print([(d,len(collisions[d])) for d in range(2,13)])
    print("Smallest ten (collisions, width):",ranked[:10])
    wanted=sorted(((a+b,a,b) for a,b in combinations(widths,2)
                   if not collisions[a] & collisions[b]))
    if wanted:
        print("Least-total-width pairs rejecting all these samples:",wanted[:8])
    failures=Counter()
    for delta,k,t,n in words:
        if summary(delta,3)==0 and summary(delta,5)==0:
            failures[n%15]+=1
    print("Modulo 3 and 5 combined collisions by span residue:", sorted(failures.items()))


def synthetic_projection_failure():
    from oriented_suffix import earliest_word
    from trace_wall_roots import advanced_word, blocks
    from check_trip import ZERO, raw, transduce

    # Same right window as the late 121-cell anchor, translated to cut 45.
    left, cut, steps = -82,45,0
    word = 3 + (255 << 10)
    openings = {left,-79,1,16}
    openings.update(-3*j for j in range(18) if (word>>j)&1)
    tape = bytes(p not in openings for p in range(left,cut)) + bytes(map(int,earliest_word()))
    targets = {}
    for k in range(17):
        z = tuple(left+i for i,v in enumerate(tape+ZERO*8) if i and not v)
        turn = left + (tape+ZERO*5).index(b"\x00\x00")
        bad = [(a,b) for a,b in zip(z,z[1:]) if b<cut+116 and (b-a)%3==2]
        if k in (0,1,13,16):
            virtual = []
            for b in blocks(z):
                dl,dr = b.gaps
                if dl is not None and b.high < cut+10 and dr%3==1 and dl-dr==3:
                    t = (dr-1)//3
                    h = mask(b.holes,b.high)
                    n = h.bit_length()+t
                    if summary(advanced_word(h,t),9)==summary((1<<n)-1,9):
                        virtual.append((b.low,b.high,t,n))
            targets[k] = (steps, turn, virtual,bad)
        if k==16:
            break
        out, n, f, _, _ = transduce(tape)
        assert out is not None and raw(tape)==(out,n,f)
        tape=out
        left-=1
        steps+=n
    assert targets == {
        0:(0,0,[],[]),
        1:(265,71,[(-54,-6,7,24)],[]),
        13:(5127,-6,[(-75,-6,0,24)],[]),
        16:(5378,119,[],[(-82,-2)]),
    }
    print("Synthetic projected-epoch nonclosure:",targets)


if __name__ == "__main__":
    algebra()
    sample()
    synthetic_projection_failure()
