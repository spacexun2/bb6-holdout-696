"""Check the affine right input and shallow edits on the late #696 orbit."""

from collections import Counter
from time import monotonic

from check_reset import checkpoints
from oriented_suffix import generate_graph


CYCLE = [5, *range(7,19), 6]
WIDTHS = (3,6,9,18,32,64)


def source(word, i):
    reverse = tuple(int(c=="0") for c in reversed(word[:3]))
    first = 0 if i==12 else reverse[0]
    return first | (reverse[1]<<1) | (reverse[2]<<2)


def affine(value, feed, growth):
    return (value ^ (value<<3) ^ feed) << growth


def shallow(value, width, distance):
    """The first 00 is at cut minus distance, with distance at least two."""
    if distance > width + 1:
        return value
    flipped = 3 << (distance - 2)
    tail = value & -(1 << (distance - 1))
    return (value ^ flipped ^ (tail << 3)) & ((1 << width) - 1)


def cycle_input(rows):
    result = 0
    for i in CYCLE:
        result = affine(result, source(rows[i][0],i), 2 if i in (6,18) else 0)
    assert result == 0x1249048104B0
    print("Fourteen-visit boundary forcing:",hex(result),
          [p for p in range(result.bit_length()) if (result>>p)&1])


def track(rows):
    table = {w:i for i,(w,_,_) in enumerate(rows)}
    deadline = monotonic()+90
    active = Counter()
    interrupted = {n:False for n in WIDTHS}
    retained = Counter()
    attempts = 0
    shallow_visits = 0
    elapsed_visits = 0
    previous = None
    init = None

    def read(tape,cut,width):
        return sum((1-tape[cut-1-j])<<j for j in range(width))

    def observe(k,step,tape,lo,hi):
        nonlocal previous,init,elapsed_visits,attempts,shallow_visits
        if k<3966:
            return
        assert monotonic()<deadline
        p=hi-120
        w="".join(map(str,tape[p:hi+1]))
        i=table[w]
        vals={n:read(tape,p,n) for n in WIDTHS}
        if previous is not None:
            old_hi,old_i,old_word,turn,vals0=previous
            old_p=old_hi-120
            grew=hi-old_hi
            if old_i>=5 and turn>=old_p-1:
                active[old_i]+=1
                assert turn>=old_p+2 or old_i==12 and turn==old_p+1
                assert grew==(2 if old_i in (6,18) else 0)
                if old_i==5:
                    init=vals0
                    elapsed_visits=0
                    interrupted.update((n,False) for n in WIDTHS)
                for n in WIDTHS:
                    assert vals[n]==affine(vals0[n],source(old_word,old_i),grew) & ((1<<n)-1)
                if init is not None:
                    elapsed_visits+=1
                    if elapsed_visits==14:
                        attempts+=1
                        for n in WIDTHS:
                            if not interrupted[n]:
                                value=init[n]
                                for i0 in CYCLE:
                                    value=affine(value,source(rows[i0][0],i0),2 if i0 in (6,18) else 0)
                                assert vals[n]==value & ((1<<n)-1)
                                retained[n]+=1
                        init=None
            elif turn < old_p - 1:
                assert grew==0
                shallow_visits += 1
                for n in WIDTHS:
                    assert vals[n] == shallow(vals0[n], n, old_p-turn)
                    if init is not None:
                        interrupted[n] |= vals[n] != vals0[n]
            else:
                assert init is None  # Active transient before the first cycle.
        turn=tape.index(b"\x00\x00",lo,hi+7)
        previous=hi,i,w,turn,vals

    last=None
    for last in checkpoints(8000,observe):
        pass
    print("Checked near-cut affine update on",sum(active.values()),
          "actual recurrent active visits through step",last[1])
    print("Checked exact shallow edits on", shallow_visits, "actual visits.")
    print("Complete fourteen-visit cycles:",attempts)
    print("Cycles with no intervening edit to a band of each width:",
          [(n,retained[n]) for n in WIDTHS])


if __name__=="__main__":
    rows=generate_graph()
    cycle_input(rows)
    track(rows)
