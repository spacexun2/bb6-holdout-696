"""Independently check the exact halving branch in the #55875 pure-bell return."""

from pathlib import Path
from itertools import product
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"wave2"/"55875"))
from batched import Right,transition
from macro import decode_machine,exact,local_position
from trace import ORIGINAL


def action(left,right,expected):
    q,cost,n,kind=transition(left,"A",right)
    assert q=="A" and kind==expected,(q,kind,expected)
    return cost,n


def fixture(body):
    r=Right(body)
    return r


def check_fold(p,tail):
    left=[]
    right=fixture("01"*(p-1)+"10010"+tail)
    q=p//2-1
    total=0
    sequence=["A0101","A0110-y"]+["A00-y"]*(q>1)+["A00-edge"]
    for kind in sequence:
        spent,n=action(left,right,kind)
        total+=spent
        if kind=="A00-y":
            assert n==q-1
    assert not left and right.expand()==("01"*(q-1)+"10010"+"10"*(q-1)+"0101010"+tail).rstrip("0")
    assert total==3*q*q+13*q+15


def check_terminal():
    rules=decode_machine(ORIGINAL)
    for rest in product("01",repeat=6):
        tape=local_position("","0110"+"".join(rest))
        q,h="A",0
        for _ in range(13):
            assert h<4
            q,h=exact(rules,tape,h,q,1)
        assert q=="C" and h not in tape
    # Real raw comparison across increasing sizes; the universal equation
    # in the note follows by iterating the protected-prefix identities.
    for power in range(3,9):
        n=(1<<power)-4
        time=(1<<(2*power))+(1<<power)+power-17
        tape=local_position("","01"*n)
        q,h=exact(rules,tape,0,"A",time)
        assert q=="C" and h not in tape,(power,time,q,h)
        print("raw synthetic",power,n,"C0 after",time)


def check_surviving_phase(v,u):
    right=Right()
    right.prepend(("01",(1<<v)*u-4))
    left=[]
    for kind in ("A0101","A00-y","A00-edge"):
        action(left,right,kind)
    for i in range(v-1):
        q=(1<<(v-2-i))*u-2
        for kind in ["A0101","A0110-y"]+["A00-y"]*(q>1)+["A00-edge"]:
            action(left,right,kind)
    tail="".join("10"*((1<<j)*u-3)+"0101010" for j in range(v-1))
    tail+="10"*((1<<(v-1))*u-2)
    assert not left and right.expand()==("01"*(u-3)+"10010"+tail).rstrip("0")


if __name__=="__main__":
    for p in (4,6,8,14,20,58):
        for tail in ("","1","100101001","0111"):
            check_fold(p,tail)
    for v in range(2,9):
        for u in (3,5,7):
            check_surviving_phase(v,u)
    check_terminal()
    print("protected halving identity, exact synthetic cost, and 21 odd-factor continuations verified")
