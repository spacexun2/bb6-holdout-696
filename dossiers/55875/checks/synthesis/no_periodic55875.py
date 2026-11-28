"""Arithmetic companion for the #55875 first-return formulas."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/"fold-even"))
from return_length import return_length as even_length

def valuation(x):
    assert x>0
    return (x&-x).bit_length()-1

def linear(v):
    """For v>=1, F(2**v*u)=A*u+B for odd u>=3."""
    assert v>=1
    if v==1:
        return 3,0
    if v%2:
        numerator=7*(1<<(v-1))+2
        assert numerator%3==0
        return numerator//3,1
    a=1<<(v-1)
    b,delta,e=0,1,v-1
    while True:
        if e==1:
            return 3*a,3*b+3*(delta+1)//2
        if not e%2:
            scale=(7*(1<<e)+2)//3
            assert a%(1<<e)==b%(1<<e)==0
            assert scale*3==7*(1<<e)+2
            return scale*(a>>e),scale*(b>>e)+delta
        h=(e-1)//2
        if not h%2:
            return 3*a,3*b+(3*h+3*delta+3)//2
        add=(h+delta+2)//2
        if add%2:
            return 3*a,3*(b+add)
        add+=2
        assert 0<add<(1<<e)
        b+=add
        delta=-3
        new=valuation(add)
        assert new<e and (b&-b)==1<<new
        e=new

def low_risk_family(seed,m):
    """Return a trace of cosets forced into every closed set modulo m."""
    assert seed>=10 and m>=1
    e=valuation(m)
    q=m>>e
    r=seed%(1<<e)
    s=seed%q
    out=[]
    while e:
        original=(e,r,s)
        if r%2:
            v=0
            e-=1
            r=((3*r+1)//2)%(1<<e)
            s=((3*s+1)*pow(2,-1,q))%q
        else:
            v=valuation(r) if r else (e if e<=2 or e%2 else e+1)
            a,b=linear(v)
            assert valuation(a)<v
            low_bits=max(1,e-v)
            ru=(r>>v) if r else 1
            e=low_bits+valuation(a)
            r=(a*ru+b)%(1<<e)
            s=(a*(s*pow(1<<v,-1,q))+b)%q
        assert e<original[0] or (e==original[0] and r%2)
        out.append((original,v,(e,r,s)))
    return q,s,out

def even_checkpoint(x):
    assert x%2==0
    y=one_turn(x)
    if y is None or not y%2:
        return y,0
    a=valuation(y+1)
    return 3**a*((y+1)>>a)-1,a

def one_turn(x):
    assert x>=10
    v=valuation(x)
    if not v:
        return (3*x+1)//2
    u=x>>v
    if v>=3 and u==1:
        return None
    a,b=linear(v)
    return a*u+b

def checks(power, samples):
    seen={}
    for v in range(1,power+1):
        a,b=linear(v)
        assert a>0 and valuation(a)<v,(v,a,b)
        for u in (3,5,7,101,100000001):
            x=(1<<v)*u
            if x<10:
                continue
            y=one_turn(x)
            assert y>x,(x,y)
            if not v%2:
                assert y==even_length(x-4)+4
        if v%2==0:
            assert b>0 and valuation(b)<valuation(a) and b<=14*v,(v,a,b)
        if v%2==1 and v>=3:
            assert b==1 and valuation(a)==1
        seen[v]=valuation(a)
    quiet=0
    longest=0
    for j in range(2,30):
        t=3**(j-1)
        assert pow(2,t,3**j)==3**j-1
    for i in range(1,samples+1):
        seed=10+77*i*i
        q,s,trace=low_risk_family(seed,i)
        assert q%2 and 0<=s<q
        longest=max(len(trace),longest)
        for fourth in (1,3,5,7,9,11):
            m=(1<<min(power,1+i%37))*i*fourth
            qt,t,extra=low_risk_family(seed,m)
            assert qt%2 and 0<=t<qt
        even=seed+(seed%2)
        compressed,moves=even_checkpoint(even)
        raw=one_turn(even)
        for _ in range(moves):
            assert raw and raw%2
            raw=one_turn(raw)
        assert raw==compressed and (raw is None or raw%2==0)
        quiet+=1
    return dict(range_of_coeff_checks=[1,power], samples=quiet,
                coset_stages_seen=longest,odd_power_offsets={v:seen[v] for v in (3,5,11,23) if v<=power})

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--power",type=int,default=1024)
    p.add_argument("--samples",type=int,default=1000)
    p.add_argument("--show",type=int,default=0)
    p.add_argument("--start",type=int,default=10)
    a=p.parse_args()
    print(json.dumps(checks(a.power,a.samples)))
    if a.show:
        q,s,out=low_risk_family(a.start,a.show)
        print(json.dumps(dict(modulus=a.show,start=a.start,odd_part=q,residue=s,cosets=out)))

