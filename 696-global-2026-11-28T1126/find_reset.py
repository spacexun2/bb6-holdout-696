"""Find the least two-reset clocks in the stable one-positive-left-clip class."""

from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"696-global-2026-11-28T1057"))
from bridge_check import valuation
from analyse import divide_pass, first_mismatch, lowbit, synthesize_packed_root


def matches(max_clock=24,max_span=120):
    for c in range(2,max_clock+1):
        g=lowbit(c+1)
        p=c+1-g
        if not p or p!=lowbit(p):
            continue
        for n in range(p,max_span+1,2*p):
            for rho in range(g,p,2*g):
                j=synthesize_packed_root(c,n,[(g,rho,p-rho)])
                for r in range(1,c):
                    monomial=1^(j<<r)
                    b=valuation(monomial)-1
                    if b<2:
                        continue
                    old=monomial
                    for _ in range(b+1):
                        old=divide_pass(old)
                    if first_mismatch(old,b)!=r:
                        continue
                    assert first_mismatch(j,c) is None
                    yield b,c,n,g,p,rho,r,old,j


if __name__=="__main__":
    cases=sorted(matches())
    assert cases
    for b,c,n,g,p,rho,r,old,j in cases[:18]:
        print(f"B={b} C={c} n={n} a={g} P={p} rho={rho} r={r} Jold={old:#x} J={j:#x}")
