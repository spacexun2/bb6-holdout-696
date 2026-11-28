"""Construct forced coset steps for an example of the modular impossibility."""
from collections import deque
from math import gcd
import argparse
import json

from no_periodic55875 import low_risk_family

def witness(seed,modulus,lower_bit,cap=1000000):
    q,s,path=low_risk_family(seed,modulus)
    assert q<=cap,"odd modulus exceeds the witness search budget"
    two=pow(2,-1,q)
    third_power=1
    d=q
    for j in range(q.bit_length()):
        if d%3: break
        d//=3
        third_power*=3
    if third_power==1:
        exponent=lower_bit
    else:
        generator=third_power//3
        multiplier=(lower_bit+generator-1)//generator
        exponent=generator*(multiplier|1)
    target=pow(2,exponent,q)
    graph={s:None}
    remaining=deque([s])
    while remaining:
        state=remaining.popleft()
        if state==target:
            answer=[]
            while graph[state] is not None:
                previous,link=graph[state]
                answer.append((previous,link,state))
                state=previous
            return dict(modulus=modulus,true_seed=seed,coset_steps=path,
                        odd_modulus=q,full_odd_cosets=list(reversed(answer)),
                        exponent=exponent,odd_residue=target,graph_nodes=len(graph))
        f=((3*state+1)*two)%q
        g=((9*state+2)*two*two)%q
        for next_value,link in ((f,"odd"),(g,"v=1 then odd")):
            if next_value not in graph:
                graph[next_value]=(state,link)
                remaining.append(next_value)
    raise AssertionError("no finite witness in odd residue graph")

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--modulus",type=int,default=23040)
    p.add_argument("--seed",type=int,default=10)
    p.add_argument("--exponent-floor",type=int,default=81)
    a=p.parse_args()
    assert a.exponent_floor>=3
    print(json.dumps(witness(a.seed,a.modulus,a.exponent_floor)))
