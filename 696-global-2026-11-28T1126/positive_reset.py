"""Independent raw and atom-level replay of three neighboring-wall witnesses."""

from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"696-global-2026-11-28T1057"))
from private_reset import bit_at, block_ending, div_u, first_gap, holes, raw, transduce

ORIGINAL_WORD=0x13131
NEXT_WORD=0x70f0f


def seed(change):
    head=-140
    predecessor={-61} if change=="predecessor" else {-64,-61}
    old=div_u((ORIGINAL_WORD<<1)^1)
    successor={4,7,13,25}
    if change!="successor":
        successor.add(16)
    spare={92,95,101}|{162+97*i+j for i in range(10) for j in (0,1)}
    zeros={head}|predecessor|holes(old,3)|successor|spare
    tape=bytes(int(p not in zeros) for p in range(head,max(zeros)+2))
    return tape,head


def left_tip(tape,head,right_tip):
    return right_tip-3*(block_ending(tape,head,right_tip).bit_length()-1)


def left_gap(tape,head,tip):
    left=next(p for p in range(tip-1,head,-1) if not bit_at(tape,head,p))
    return tip-left


def replay(change):
    tape,head=seed(change)
    step=0
    before_bridge=after_bridge=before_left=None
    seen=[]
    for _ in range(64):
        updated,cost,f,atoms,stop=transduce(tape)
        assert (updated,cost,f)==raw(tape)
        assert updated is not None and not f
        if not atoms:
            head-=1
            tape=updated
            step+=cost
            continue
        q=head+stop
        new_head=head-1
        step+=cost
        seen.append(q)
        if len(seen)==1:
            assert q==4 and block_ending(updated,new_head,0)==ORIGINAL_WORD
            assert left_gap(updated,new_head,-48)==13
            assert first_gap(updated,new_head,0)==7
            print(f"  first root at {step}, head {new_head}")
        elif q==1:
            p=block_ending(tape,head,-61)
            qword=block_ending(tape,head,0)
            before_bridge=(p,qword,left_gap(tape,head,left_tip(tape,head,0)),
                           first_gap(tape,head,0))
            assert before_bridge[2:]==(7,1)
            assert block_ending(updated,new_head,-3)==NEXT_WORD
            after_bridge=(block_ending(updated,new_head,-3),left_gap(updated,new_head,-57),
                          first_gap(updated,new_head,-3))
            assert after_bridge==(NEXT_WORD,4,16 if change=="successor" else 13)
            print(f"  adjacent right reset at {step}, head {new_head}, before {before_bridge}, after {after_bridge}")
        elif q==-60:
            assert before_bridge and after_bridge
            before_left=(block_ending(tape,head,-3),first_gap(tape,head,-3))
            assert before_left==(NEXT_WORD^(NEXT_WORD<<1),13 if change=="successor" else 10)
            last=left_gap(updated,new_head,-51)
            assert last==16 if change=="predecessor" else last==13
            print(f"  positive-age left reset at {step}, head {new_head}, new left gap {last}")
        elif q==-2:
            assert before_left
            assert block_ending(tape,head,-3)==(1<<20)-1
            gap=left_gap(tape,head,-60)
            assert gap==(7 if change=="predecessor" else 4)
            assert block_ending(updated,new_head,-63)==1
            print(f"  packed right contact from step {step-cost}, gap {gap}, returns at {step}, head {new_head}")
            if change=="predecessor":
                return before_bridge,after_bridge,before_left
        elif q==-63:
            assert change=="main" and bit_at(updated,new_head,-63)
            left=next(p for p in range(-64,new_head,-1) if not bit_at(updated,new_head,p))
            right=next(p for p in range(-62,new_head+len(updated)+1) if not bit_at(updated,new_head,p))
            assert (right-left)%3==2
            print(f"  orientation failure after step {step}, head {new_head}, gap ({left},{right})")
            return before_bridge,after_bridge,before_left
        elif change=="successor" and before_left:
            return before_bridge,after_bridge,before_left
        tape,head=updated,new_head
    raise AssertionError((change,seen))


if __name__=="__main__":
    outcomes={}
    for change in ("main","successor","predecessor"):
        print(change)
        outcomes[change]=replay(change)
    assert outcomes["main"][0]==outcomes["successor"][0]
    assert outcomes["main"][1]==outcomes["predecessor"][1]
    assert outcomes["main"][2]==outcomes["predecessor"][2]
