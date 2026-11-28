"""Check the reset-bridge filters on model words and the saved #696 event table."""

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
from pathlib import Path
import sys

PREVIOUS = Path(__file__).resolve().parent.parent / "696-global-2026-11-28T1030"
sys.path.insert(0, str(PREVIOUS))
from analyse import cascade, check_geometry, divide_pass, lowbit, synthesize_packed_root, table, unpack_age


def valuation(word):
    assert word
    v=0
    while word.bit_count()%2==0:
        word=divide_pass(word)
        v+=1
    return v


@dataclass(frozen=True)
class Requirement:
    kind: str
    exact: int | None = None
    divisor: int = 1
    minimum: int = 1

    def admits(self, observed, is_exact=True):
        if self.exact is not None:
            return self.exact==observed if is_exact else self.exact>=observed
        return not is_exact or (observed>=self.minimum and observed%self.divisor==0)


def required(bridge, clock, span, edits):
    right_bit=lowbit(bridge)
    if not edits or edits[0][0]>0:
        grid=lowbit(clock+1)
        if right_bit<grid:
            return Requirement("odd-grid exact",exact=right_bit)
        return Requirement("odd-grid multiple",divisor=grid)

    d=span-sum(retreat for _,retreat,_ in edits)
    if len(edits)==1:
        grid,wait=lowbit(span),clock+1
    else:
        _,retreat,spacing=edits[0]
        grid,wait=lowbit(edits[1][1]),retreat+spacing
    v=grid-wait
    assert d>0 and 0<v<grid
    g=lowbit(bridge+d)
    if g!=v:
        return Requirement("immediate distinct",exact=min(g,v))
    if right_bit<g:
        return Requirement("immediate cancellation exact",exact=g+right_bit)
    return Requirement("immediate cancellation multiple",divisor=g,minimum=2*g)


def odd_binomial(n, k):
    return k>=0 and k&n==k


def packed_bridge_order(bridge, clock, span, edits, bound):
    """Find the first nonzero coefficient of Y^clock(1 + X^bridge J) up to bound."""
    clip_terms=[]
    d=span
    for age,retreat,_ in reversed(edits):
        d-=retreat
        clip_terms.append((clock-age,bridge+d))
    for k in range(bound+1):
        bit=(k==clock) ^ odd_binomial(bridge+span,k+1) ^ odd_binomial(bridge,k+1)
        for offset,exponent in clip_terms:
            bit ^= odd_binomial(exponent,k-offset)
        if bit:
            return k
    return None


def test_model():
    tally=Counter()
    schedules=[]
    for power in (4,8,16,32,64):
        schedules.append((power-1,power,[]))
        for g in (1,2,4,8):
            if g<power:
                schedules.append((g+power-1,power,[(g,g,power-g)]))
        for wait in range(2,power):
            for retreat in range(1,wait):
                schedules.append((wait-1,power,[(0,retreat,wait-retreat)]))
                if power>=8:
                    schedules.append((wait+2*power-1,2*power,
                                      [(0,retreat,wait-retreat),(wait,power,power)]))
    for clock,power,edits in schedules:
        for odd in (1,3,5):
            span=power*odd
            check_geometry(clock,clock,edits)
            assert cascade(clock,span,edits).startswith("match")
            root=synthesize_packed_root(clock,span,edits)
            assert root&1 and root.bit_count()%2
            for bridge in range(1, min(clock,17)):
                condition=required(bridge,clock,span,edits)
                actual=valuation(1^(root<<bridge))
                assert condition.admits(actual), (clock,span,edits,bridge,condition)
                assert packed_bridge_order(bridge,clock,span,edits,clock+actual)==clock+actual
                tally[condition.kind]+=1
    print("Packing model / exact valuations:", dict(sorted(tally.items())), "total",sum(tally.values()))


def latest_valuation(clock, edits):
    if not edits:
        return clock,True
    last_age=edits[-1][0]
    if last_age:
        return clock-last_age,True
    return clock+1,False


def test_observations():
    previous={}
    tally=Counter()
    kinds=Counter()
    examples={}
    for row in table(PREVIOUS/"data"/"observed-candidates.tsv"):
        tag,tip,trip=map(int,(row["tag"],row["right"],row["trip"]))
        prior=previous.get(tag)
        previous[tag]=row
        clock,age,span,edits=unpack_age(row)
        if clock<0 or not cascade(clock,span,edits).startswith("match"):
            continue
        tally["clock-surviving"]+=1
        if prior is None:
            continue
        bridge=int(prior["trailing"])
        if int(prior["right"])-3*bridge!=tip:
            continue
        prior_clock,prior_age,prior_span,prior_edits=unpack_age(prior)
        if prior_clock<0:
            continue
        assert 0<bridge<clock and trip>int(prior["trip"])
        expect,exact=latest_valuation(prior_clock,prior_edits)
        if prior["word_hex"]!="-":
            actual=valuation(int(prior["word_hex"],16))
            assert actual==expect if exact else actual>=expect
        elif exact:
            actual=expect
            tally["linked clock-derived (wide prefix)"]+=1
        else:
            tally["linked only a lower bound"]+=1
            continue
        condition=required(bridge,clock,span,edits)
        kinds[condition.kind]+=1
        excluded=not condition.admits(actual+1)
        tally["linked exact"]+=1
        tally["excluded by bridge" if excluded else "bridge test passes"]+=1
        if excluded and condition.kind not in examples:
            examples[condition.kind]=(trip,int(prior["trip"]),tag,clock,bridge,actual+1)
    print("Saved reachable event table:",dict(tally))
    print("Linked test kinds:",dict(sorted(kinds.items())))
    for kind,example in sorted(examples.items()):
        print("Rejected (trip, preceding trip, tag, new clock, bridge retreat, prior valuation+1):",kind,example)


def test_full_bridge_trace(path):
    trace_archive=PREVIOUS/"data"/"observed-candidates.tsv"
    survivors={}
    for row in table(trace_archive):
        b,_,n,edits=unpack_age(row)
        schedule=cascade(b,n,edits) if b>=0 else ""
        if schedule.startswith("match"):
            survivors[(int(row["trip"]),int(row["tag"]))]=(row,schedule)

    previous={}
    tallies=Counter()
    filtered=Counter()
    kinds=Counter()
    with path.open(encoding="ascii",newline="") as source:
        for current in csv.DictReader(source,delimiter="\t"):
            tag=int(current["tag"])
            prior=previous.get(tag)
            previous[tag]=current
            key=(int(current["trip"]),tag)
            if key not in survivors:
                continue
            row,schedule=survivors.pop(key)
            b,_,n,edits=unpack_age(row)
            branch=schedule.removeprefix("match (").removesuffix(")")
            if prior is None or int(prior["clock"])<0:
                tallies[branch,"unlinked"]+=1
                continue
            r=int(prior["retreat"])
            if int(prior["tip"])-3*r!=int(row["right"]):
                tallies[branch,"unlinked"]+=1
                continue
            assert int(current["tip"])==int(row["right"])
            assert int(current["clock"])==b and 0<r<b
            old_clock=int(prior["clock"])
            a=int(prior["lastLeft"])
            v=old_clock if a<0 else (old_clock-a if a>0 else old_clock+1)
            exact=a!=0
            if not exact and prior["word"]:
                exact=True
                actual=valuation(int(prior["word"],16))
                assert actual>=v
                v=actual
            condition=required(r,b,n,edits)
            kinds[condition.kind]+=1
            simple_reject=not condition.admits(v+1,is_exact=exact)
            order=b+v+1
            specified=packed_bridge_order(r,b,n,edits,order if exact else order-1)
            exact_reject=specified!=order if exact else specified is not None
            assert not simple_reject or exact_reject
            if simple_reject:
                filtered[branch,"by dyadic cases"]+=1
            elif exact_reject:
                filtered[branch,"additional coefficient-order rejection"]+=1
            if exact_reject:
                result="rejected exact" if exact else "rejected lower bound"
            else:
                mismatch=int(row["root_mismatch"])
                assert 0<=mismatch<int(row["root_span"])-1
                assert mismatch==int(current["retreat"])
                result="survived exact" if exact else "unresolved lower bound"
            tallies[branch,result]+=1
    assert not survivors, f"Missing current events: {list(survivors)[:10]}"
    print("Complete replay bridge joins:")
    for (branch,result),count in sorted(tallies.items()):
        print(f"  {branch:<16} {result:<24} {count:>5}")
    print("Complete replay linked test kinds:",dict(sorted(kinds.items())))
    totals=Counter()
    for (_,result),count in tallies.items():
        totals[result]+=count
    print("Complete replay totals:",dict(sorted(totals.items())))
    for (branch,reason),count in sorted(filtered.items()):
        print(f"  {branch:<16} {reason:<39} {count:>5}")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-bridge-trace",type=Path)
    args=parser.parse_args()
    if args.full_bridge_trace is None:
        test_model()
        test_observations()
    else:
        test_full_bridge_trace(args.full_bridge_trace)
