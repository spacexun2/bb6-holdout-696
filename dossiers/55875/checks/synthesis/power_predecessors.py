"""Invert one whole even-to-even return ending at an exact power of two."""
import argparse
from collections import Counter
import json
from no_periodic55875 import linear,even_checkpoint

def predecessors(t,coeff):
    goal=1<<t
    divided=goal+1
    a=0
    while divided%3==0:
        divided//=3
        a+=1
        odd=(divided<<a)-1
        for v in range(1,min(t,odd.bit_length())):
            A,B=coeff[v]
            u,r=divmod(odd-B,A)
            x=u<<v
            if not r and u&1 and x>=10 and (v<3 or u>=3):
                assert even_checkpoint(x)==(goal,a)
                yield v,a,u,x

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--last",type=int,default=1025)
    p.add_argument("--small",type=int,default=145)
    args=p.parse_args()
    coeff={v:linear(v) for v in range(1,args.last+1)}
    logs={}
    counts=Counter()
    branches=Counter()
    for t in range(3,args.last+1,2):
        results=list(predecessors(t,coeff))
        if results:
            if t<=args.small:
                logs[t]=[(v,a,u,x) for v,a,u,x in results]
            counts.update(v for v,a,u,x in results)
            branches.update((v,a) for v,a,u,x in results)
    print(json.dumps(dict(limit=args.last,val_counts=sorted(counts.items()),by_branch=sorted(branches.items()),
                          examples=logs)))
