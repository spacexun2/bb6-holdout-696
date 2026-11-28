"""A bounded inverse search for the first potentially dangerous shared fold."""
from contextlib import redirect_stdout
from io import StringIO

from cohort import (
    enumeration, first_pair, generate_graph, group_in_band, leading, main_move,
    trailing, visible_mask,
)


def divide_u(word):
    if not word or word.bit_count()%2:
        return None
    limit = (1 << leading(word))-1
    quotient=word&limit
    shift=1
    while shift<leading(word):
        quotient=(quotient^(quotient<<shift))&limit
        shift*=2
    assert quotient^(quotient<<1)==word
    return quotient


def metadata(rows, table):
    vertex,cut,h,degree=1031,0,35,12
    entries=[]
    for age in range(31):
        _,mask,_,following,_=table[vertex]
        point=first_pair(mask,cut)
        _,_,growth,_,_=main_move(rows,table,vertex)
        assert point is None or point>=h
        view=group_in_band(mask,h,cut) if h>=cut else 0
        retreat=0
        if point==h:
            retreat=trailing(view)
            assert retreat==4 or (h-3*retreat>=cut)
        entries.append((vertex,cut,h,degree,retreat,view))
        vertex,cut,h,degree=following,cut+growth,h-3*retreat,degree+1-retreat
    assert (vertex,cut,h,degree)==(1031,4,2,32)
    return entries


def inverse_step(entries, age, state):
    row,cut,h,dmax,r,visible=entries[age]
    y,pred=state
    current=divide_u((y<<r)^bool(r))
    if current is None or not current&1 or leading(current)>dmax:
        return
    if r and trailing(current)!=r:
        return
    if visible_mask(current,h,cut)!=visible:
        return
    if row==1025 and visible_mask(current,h,cut-3)!=visible:
        return
    lo=h-3*leading(current)
    if lo-pred<4:
        return
    yield (current,pred),0
    for previous in range(pred+3,-1,3):
        q=previous+1
        k=(h-q)//3
        if q<cut and leading(current)<k<=dmax:
            yield (current^(1<<k),previous),(previous-pred)//3


def search(entries):
    total=0
    retained=[]
    for length in range(1,34):
        pred=2-3*(length-1)-4
        if pred>-2 or (pred+2)%3:
            continue
        states={((1<<length)-1,pred): {()}}
        for age in range(30,-1,-1):
            if not states:
                break
            old={}
            for u,histories in states.items():
                for v,retreat in inverse_step(entries,age,u):
                    if age==0 and v!=(0x11cb,-2):
                        continue
                    extra=((age,retreat),) if retreat else ()
                    old.setdefault(v,set()).update(extra+t for t in histories)
            states=old
            total+=len(states)
            assert total<250000
        if states:
            assert set(states)=={(0x11cb,-2)}
            retained.append((length,pred,sorted(states[(0x11cb,-2)])))
    print("Inverse states across 33 packed spans:",total)
    print("Retained packed spans, predecessor, and complete histories:",retained)
    return retained


def pulse(word, retreat):
    after = word ^ (word << 1)
    return (after ^ 1) >> retreat if retreat else after


def check_predecessor(entries):
    retreats = [r for _, _, _, _, r, _ in entries]
    assert [r for r in retreats if r] == [1, 1, 1, 1, 1, 2, 4]
    for width in (13, 14):
        projected = 0x1cb
        for retreat in retreats:
            width -= retreat
            projected = pulse(projected, retreat) & ((1 << width) - 1)
        assert projected == 3

    predecessor = 0x11cb
    for retreat in retreats:
        predecessor = pulse(predecessor, retreat)
    assert predecessor == 0x1e8de090d
    tails = []
    for full_passes in (5, 4, 0):
        tails.append(trailing(predecessor))
        predecessor = pulse(predecessor, tails[-1])
        for _ in range(full_passes):
            predecessor = pulse(predecessor, 0)
    assert tails == [1, 1, 2]
    print("Protected projections: 0b11 (13 columns), 0b011 (14 columns).")
    print("Retreats without an older predecessor at ages 0, 5, 9:", tails)


def main():
    with redirect_stdout(StringIO()):
        table,_=enumeration()
        rows=generate_graph()
    entries=metadata(rows,table)
    assert search(entries)==[(16,-47,[((0,1),(5,1),(9,1),(11,1),(13,4),(19,1),(22,2),(26,4))])]
    check_predecessor(entries)


if __name__=="__main__":
    main()
