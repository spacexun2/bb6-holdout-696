"""Falsify clock-only exclusions using the existing finite exposure."""

import csv
from collections import Counter
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"696-global-2026-11-28T1057"))
from bridge_check import PREVIOUS, packed_bridge_order
from analyse import cascade, table, unpack_age


def main(path):
    rows={}
    for row in table(PREVIOUS/"data"/"observed-candidates.tsv"):
        c,_,n,edits=unpack_age(row)
        if c>=0 and cascade(c,n,edits)=="match (positive first)":
            rows[int(row["trip"]),int(row["tag"])]=(row,c,n,edits)
    last={}
    clocks=Counter()
    one_clip=Counter()
    witness=[]
    with path.open(encoding="ascii",newline="") as source:
        for event in csv.DictReader(source,delimiter="\t"):
            tag=int(event["tag"])
            prior=last.get(tag)
            last[tag]=event
            trip=int(event["trip"])
            sample=rows.get((trip,tag))
            if sample is None:
                continue
            assert prior
            row,c,n,edits=sample
            b,r,age=(int(prior[k]) for k in ("clock","retreat","lastLeft"))
            assert int(prior["tip"])-3*r==int(row["right"])
            a,rho,s=edits[0]
            exact=age!=0
            order=c+(b if age<0 else b-age if exact else b+1)+1
            observed=packed_bridge_order(r,c,n,edits,order if exact else order-1)
            if (observed!=order if exact else observed is not None):
                continue
            clocks[b,c,a,r,rho,s]+=1
            if len(edits)==1:
                one_clip[b,c,a,r,rho,s]+=1
            if (b,c,a,r,rho,s)==(2,4,1,1,1,3) and age<0 and len(edits)==1:
                witness.append((trip,tag,n,int(row["root_mismatch"])))
    print(f"{sum(clocks.values())} positive-first survivors, {len(clocks)} distinct tuples.")
    print("Most common tuples (B,C,first age,bridge retreat,left retreat,left spacing):")
    print(clocks.most_common(12))
    print("Single positive left clip:",sum(one_clip.values()))
    print("Same two clocks and both retreats/spacings as the private witness with unedited preceding epoch:",
          len(witness), "first five (trip,tag,span,old root mismatch):", witness[:5])


if __name__=="__main__":
    main(Path(sys.argv[1]))
