"""Finite raw checks of the scalar bridge in the original and BusyCoq variant."""
from pathlib import Path
import sys

from no_periodic55875 import linear,one_turn,even_checkpoint,valuation
from power_predecessors import predecessors

BASE=Path(__file__).resolve().parent.parent/"wave2"/"55875"
sys.path.insert(0,str(BASE))
from trace import ORIGINAL,REPRESENTATIVE
from macro import decode_machine

def raw(machine,n=None,cap=30000):
    steps=decode_machine(machine)
    ones=set() if n is None else {-1} | {2*k+1 for k in range(n)}
    q='A'
    h=0
    for t in range(cap+1):
        b=int(h in ones)
        action=steps[q][b]
        if action=='---':
            return None,t
        if t and q=='A' and not b and h-1 in ones and min(ones)==h-1:
            edge=max(ones)-h
            if edge>=1 and edge%2:
                size=(edge+1)//2
                if len(ones)==size+1 and all(h+2*k+1 in ones for k in range(size)):
                    return size,t
        if action[0]=='1':
            ones.add(h)
        else:
            ones.discard(h)
        h+=1 if action[1]=='R' else -1
        q=action[2]
    raise ValueError(f"raw step cap n={n} machine={machine}")

def startup_to_six(machine):
    steps=decode_machine(machine)
    ones=set()
    q='A'
    h=0
    for t in range(250):
        if q=='A' and {k-h for k in ones}=={-1,1,3,5,7,9,11}:
            return t
        b=int(h in ones)
        action=steps[q][b]
        assert action!='---'
        if action[0]=='1': ones.add(h)
        else: ones.discard(h)
        h+=1 if action[1]=='R' else -1
        q=action[2]
    raise AssertionError("Startup did not reach P(6)")

def even_bounds():
    assert 4*(1<<30) > (30+12)*(14*30+1)**3
    for v in range(6,30,2):
        a,b=linear(v)
        w=valuation(a)
        if not b%2:
            assert valuation(b)<w
            continue
        exponent=valuation(b+1)
        assert exponent<w
        d=3**exponent*((b+1)>>exponent)-1
        assert valuation(d)<w-exponent
    assert linear(4)==(20,7)
    assert tuple(i for i in range(12) if pow(2,i,45)==17)==(9,)
    assert pow(2,12,45)==1
    assert even_checkpoint(176)==(512,2)
    assert linear(5)==(38,1)
    assert pow(2,9,19)==18
    assert all((2*(pow(2,r,19)+1))%19!=9 for r in (3,9,15))
    print("Even-to-even exclusion verified for v=6..28, bound base v=30, modular exceptions v=4 and v=5.")

if __name__=="__main__":
    even_bounds()
    t=0
    for machine in (ORIGINAL,REPRESENTATIVE):
        start=startup_to_six(machine)
        print("P(6) startup",start,machine)
        t+=start
        for n in (*range(6,42),44,60,76,92):
            x=one_turn(n+4)
            value,spent=raw(machine,n)
            assert value==(None if x is None else x-4),(n,value,x)
            t+=spent
    print("80 fixtures, raw instructions",t)
