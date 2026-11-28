"""A private #696 tape that loses the protected mismatch without a side edit."""

from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"696-campaign-2026-11-28T0015"))
from check_trip import raw, transduce


def holes(word, h):
    return {h-3*i for i in range(word.bit_length()) if word>>i&1}


def div_u(word):
    parity, current = 0, 0
    for i in range(word.bit_length()-1):
        parity ^= word>>i&1
        current |= parity<<i
    assert current ^ (current<<1)==word
    return current


def bit_at(tape, head, p):
    at=p-head
    return tape[at] if 0<=at<len(tape) else 0


def block_ending(tape, head, right_tip):
    assert not bit_at(tape,head,right_tip)
    word=1
    for p in range(right_tip-1,head,-1):
        if bit_at(tape,head,p):
            continue
        if (right_tip-p)%3:
            break
        word |= 1 << ((right_tip-p)//3)
    return word


def first_gap(tape,head,tip):
    right=next(p for p in range(tip+1,head+len(tape)+2) if not bit_at(tape,head,p))
    return right-tip


def main():
    initial_root=1 | (1<<12) | (1<<16)
    old=div_u((initial_root<<1)^1)
    left={-91,-85}
    companion={4,10,13,19,28,31}
    supplied_pairs={162+97*i+j for i in range(15) for j in (0,1)}
    tail={92,95,101} | supplied_pairs
    head=-106
    zero={head} | left | holes(old,3) | companion | tail
    tape=bytes(int(p not in zero) for p in range(head,max(zero)+2))
    data=[]
    clock=0
    round_number=0
    for _ in range(80):
        new,steps,f,atoms,stop=transduce(tape)
        assert (new,steps,f)==raw(tape)
        assert new is not None and not f
        q=head+stop
        clock+=steps
        if atoms:
            if round_number==12:
                assert q==-11 and block_ending(tape,head,-12)==(1<<24)-1
                assert not bit_at(tape,head,-85)
                assert all(bit_at(tape,head,p) for p in (-84,-83,-82))
            data.append((round_number,q,clock))
            print(f"Deep trip {round_number}: delimiter {q}, cumulative raw steps {clock}, returned head {head-1}.")
            round_number+=1
        tape,head=new,head-1
        if len(data)==1 and atoms:
            assert q==4 and block_ending(tape,head,0)==initial_root
            assert first_gap(tape,head,0)==10
            print(f"Old right root J={initial_root:#x}, B=3. First mismatch is at 4.")
        elif len(data)==5 and atoms:
            target=block_ending(tape,head,-12)
            assert q==1 and target==1|(1<<8)|(1<<16)
            assert first_gap(tape,head,-12)==22
            assert all(bool(target>>i&1)==((i&7)==0) for i in range(target.bit_length()))
            print(f"New right root J'={target:#x}, C=7. Whole word matches f_7.")
        elif len(data)==13 and atoms:
            assert q==-11 and block_ending(tape,head,-84)==1
            assert not bit_at(tape,head,-85)
            print(f"Singleton right physical gap is {first_gap(tape,head,-84)}.")
            print("Second subsequent right cut removes a packed 24-hole input.")
        elif len(data)==14 and atoms:
            assert q==-84
            following=next(p for p in range(-83,head+len(tape)+1) if not bit_at(tape,head,p))
            predecessor=next(p for p in range(-85,head,-1) if not bit_at(tape,head,p))
            assert bit_at(tape,head,-84) and (following-predecessor)%3==2
            print(f"New type-two gap is ({predecessor},{following}).")
            print("The next deep trip consumes that singleton.")
            break
    assert len(data)==14
    assert [q for _,q,_ in data]==[4,163,260,357,1,454,551,648,745,842,939,1036,-11,-84]


if __name__=="__main__":
    main()
