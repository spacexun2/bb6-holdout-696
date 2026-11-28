"""A minimal-clock positive-first-age witness and its two projected aliases."""

from positive_reset import bit_at, block_ending, div_u, first_gap, holes, left_gap, raw, transduce


def seed(change):
    head=-60
    predecessor={-22,-16} if change=="predecessor" else {-16}
    successor={4,7,19} if change=="successor" else {4,7,10,19}
    incoming=div_u((0x19<<1)^1)
    spare={92,95,101}|{162+97*i+j for i in range(7) for j in (0,1)}
    zero={head}|predecessor|holes(incoming,3)|successor|spare
    return bytes(int(p not in zero) for p in range(head,max(zero)+2)),head


def replay(change):
    tape,head=seed(change)
    step=0
    before_bridge=after_bridge=before_positive=None
    observed=[]
    for _ in range(42):
        updated,cost,f,atoms,stop=transduce(tape)
        assert (updated,cost,f)==raw(tape)
        assert updated is not None and not f
        q=head+stop
        new_head=head-1
        step+=cost
        if atoms:
            observed.append(q)
            print(f"  delimiter {q}, steps {step-cost}..{step}, A at {new_head}")
            if len(observed)==1:
                assert q==4 and block_ending(updated,new_head,0)==0x19
                assert left_gap(updated,new_head,-12)==4 and first_gap(updated,new_head,0)==7
            elif q==-15:
                assert block_ending(updated,new_head,0)==0xb
                assert left_gap(updated,new_head,-9)==10
            elif q==1 and after_bridge is None:
                before_bridge=(block_ending(tape,head,-19),block_ending(tape,head,0),
                               left_gap(tape,head,-12),first_gap(tape,head,0))
                assert before_bridge[1:]==(0x1d,7,1)
                after_bridge=(block_ending(updated,new_head,-3),left_gap(updated,new_head,-15),
                              first_gap(updated,new_head,-3))
                assert after_bridge==(0x13,4,10 if change=="successor" else 7)
            elif q==-18:
                before_positive=(block_ending(tape,head,-3),block_ending(tape,head,19),
                                 left_gap(tape,head,-18),first_gap(tape,head,-3))
                assert before_positive[0]==0x35
                assert before_positive[2:]==(1,7 if change=="successor" else 4)
                assert block_ending(updated,new_head,-3)==0x15
                assert left_gap(updated,new_head,-15)==(13 if change=="predecessor" else 7)
                if change=="successor":
                    return before_bridge,after_bridge,before_positive
            elif q==-2:
                assert block_ending(tape,head,-3)==0x3f
                assert left_gap(tape,head,-18)==(10 if change=="predecessor" else 4)
                assert block_ending(updated,new_head,-21)==1
                if change=="predecessor":
                    return before_bridge,after_bridge,before_positive
            elif q==-21:
                assert change=="main" and bit_at(updated,new_head,-21)
                left=next(p for p in range(-22,new_head,-1) if not bit_at(updated,new_head,p))
                right=next(p for p in range(-20,new_head+len(updated)+1) if not bit_at(updated,new_head,p))
                assert (right-left)%3==2
                print(f"  new type-two gap ({left},{right})")
                return before_bridge,after_bridge,before_positive
        tape,head=updated,new_head
    raise AssertionError((change,observed))


if __name__=="__main__":
    witnesses={}
    for change in ("main","successor","predecessor"):
        print(change)
        witnesses[change]=replay(change)
    print(witnesses)
    assert witnesses["main"][0]==witnesses["successor"][0]
    assert witnesses["main"][1:]==witnesses["predecessor"][1:]
