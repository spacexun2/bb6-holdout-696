"""Exact backward language tests for #696. Python 3 standard library only.

Words are cells strictly right of a fresh A0 head, padded with infinitely many
zeros. Initial synthetic words are arbitrary finite-support tapes, not known
to be reachable from blank. No bound is imposed on any predecessor fold.
"""
from collections import deque
from functools import lru_cache
from itertools import product
import argparse

TABLE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
RULES = {(q,b): r[3*b:3*b+3] for q,r in zip("ABCDEF",TABLE.split("_")) for b in (0,1)}

def raw(word, head=0, stop=None, ordinary=None):
    tape = set(word)
    p = head
    q = "A"
    fold = None
    rightmost = head
    for n in range(200000):
        if p == stop:
            return ("at",q,tape,fold)
        b = int(p in tape)
        if p > rightmost:
            if ordinary is not None and q == "A" and not b:
                ordinary.append(p-head)
            rightmost = p
        c = RULES[q,b]
        if c == "---":
            return ("halt",p,tape,fold)
        if q == "B" and not b and fold is None:
            fold = p
        if c[0] == "1":
            tape.add(p)
        else:
            tape.discard(p)
        p += 1 if c[1] == "R" else -1
        q = c[2]
        if stop is None and p == head-1:
            assert q == "A"
            return ("return",p,tape,fold)
    raise AssertionError("raw control budget exhausted")

def endpoint_hits(y):
    def generate(start,prefix):
        if start <= y:
            yield prefix+(y,)
        for i in range(start,y-3):
            yield from generate(i+3,prefix+(i,))
    for E in generate(3,()):
        left = {s for s in range(y) if not ((s==0)^(s in E)^(s+3 in E))}
        if raw(left,-1,y)[:2] == ("at","D"):
            yield E

# Streaming trip transducer. Keep the most recent three output cells provisional.
# A successful fold flushes pending output and switches to transparent copying.
START = ("B",(0,))
COPY = ("C",())
@lru_cache(None)
def emit(state,b):
    phase, pending = state
    if phase == "C":
        return COPY,(b,)
    a = [*pending, 1]
    if phase == "B":
        if not b:
            a[-2] ^= 1
            return COPY,tuple(a)
        phase = "D"
    elif phase == "D":
        phase = "A" if b else "F"
    elif phase == "F":
        if not b:
            return None,()
        phase = "B"
    else:
        assert phase == "A"
        if not b:
            a[-1] ^= 1
            a[-4] ^= 1
            phase = "B"
    if len(a) <= 3:
        return (phase,tuple(a)),()
    return (phase,tuple(a[1:])),(a[0],)

class DFA:
    # end[i] is acceptance when the finite tape stops here (implicit zero tail).
    def __init__(self, delta, end):
        self.delta,self.end = tuple(delta),tuple(end)
    def read(self,i,s):
        for b in s:
            i = self.delta[i][b]
        return i
    def witness(self):
        parent = {0:None}
        todo = deque([0])
        while todo:
            s = todo.popleft()
            if self.end[s]:
                out = []
                while parent[s] is not None:
                    s,b = parent[s]
                    out.append(b)
                return ''.join(map(str,reversed(out)))
            for b,t in enumerate(self.delta[s]):
                if t not in parent:
                    parent[t]=(s,b)
                    todo.append(t)
        return None

def minimize(d,e):
    part = [int(a) for a in e]
    while True:
        keys = {}
        new = [keys.setdefault((e[i],part[a],part[b]),len(keys)) for i,(a,b) in enumerate(d)]
        if new == part:
            break
        part = new
    n = max(part)+1
    ds = [None]*n
    es = [False]*n
    for i,(a,b) in enumerate(d):
        ds[part[i]] = (part[a],part[b])
        es[part[i]] = e[i]
    assert part[0] == 0
    return DFA(ds,es)

def build(start,step,finish):
    ids = {start:0}
    states = [start]
    d,e = [],[]
    for s in states:
        es = []
        for b in (0,1):
            t = step(s,b)
            if t not in ids:
                ids[t] = len(states)
                states.append(t)
            es.append(ids[t])
        d.append(tuple(es))
        e.append(finish(s))
    return minimize(d,e)

def inverse(a):
    def step(s,b):
        if s is None:
            return None
        tr,i = s
        tr,bits = emit(tr,b)
        return None if tr is None else (tr,a.read(i,bits))
    def finish(s):
        while s is not None:
            tr,i = s
            if tr == COPY:
                return a.end[i]
            s = step(s,0)
        return False
    return build((START,0),step,finish)

def inverse_at_fold(a, lo, hi):
    """Restrict the parent fold coordinate relative to the child's fresh head."""
    cap = max(lo,hi if hi is not None else lo)+1
    def step(s,b):
        if s is None:
            return None
        tr,i,p=s
        if tr[0]=="B" and b==0 and (p<lo or (hi is not None and p>hi)):
            return None
        tr,out=emit(tr,b)
        return None if tr is None else (tr,a.read(i,out),min(cap,p+1))
    def finish(s):
        while s is not None:
            if s[0]==COPY:
                return a.end[s[1]]
            s=step(s,0)
        return False
    return build((START,0,2),step,finish)

def producer(E):
    # phase,position before consuming symbol; reject any extra/missing ordinary
    # endpoint through y+4; afterwards merely require a successful B0 fold.
    last = E[-1]+4
    required = set(E) | {last}
    def step(s,b):
        if s in ("ok","fail"):
            return s
        p,q = s
        ordinary = (q == "A" and b == 0)
        if p <= last and ((p in required) != ordinary):
            return "fail"
        if q == "B":
            if not b:
                return "ok" if p>last else "fail"
            q = "D"
        elif q == "D":
            q = "A" if b else "F"
        elif q == "F":
            if not b:
                return "fail"
            q = "B"
        else:
            q = "A" if b else "B"
        return (min(last+1,p+1),q)
    def finish(s):
        while s not in ("ok","fail"):
            s = step(s,0)
        return s == "ok"
    return build((1,"B"),step,finish)

def gap_family(gaps):
    # All physical encodings of arbitrary first ordinary endpoint, followed by exact gaps.
    def step(s,b):
        if s in ('ok','fail'):
            return s
        i,g,q=s
        ordinary=(q=='A' and b==0)
        if q=='B':
            if not b:
                return 'ok' if i==len(gaps) else 'fail'
            q='D'
        elif q=='D':
            q='A' if b else 'F'
        elif q=='F':
            if not b: return 'fail'
            q='B'
        else:
            q='A' if b else 'B'
        if i <0:
            if ordinary:
                return (0,0,q)
        elif i<len(gaps):
            if (g+1==gaps[i])!=ordinary:
                return 'fail'
            if ordinary:
                return (i+1,0,q)
            return (i,g+1,q)
        return (i,g,q)
    def finish(s):
        while s not in ('ok','fail'):
            s=step(s,0)
        return s=='ok'
    return build((-1,0,'B'),step,finish)

def concrete(w, exact):
    # Cylinder or exact finite-support tape, both followed by a legal producer.
    # The example ends immediately after endpoint 12. For the cylinder version,
    # enforce that its still-open remainder parses to a successful return.
    test = producer((3,8))
    if exact:
        def step(s,b):
            if s == -1:
                return -1
            if s == len(w):
                return -1 if b else s
            return s+1 if b==int(w[s]) else -1
        def finish(s):
            return s!=-1 and '1' not in w[s:]
        return build(0,step,finish)
    def step(s,b):
        i,j = s
        if i<0 or (i<len(w) and b!=int(w[i])):
            return (-1,0)
        return min(i+1,len(w)), test.delta[j][b]
    def finish(s):
        i,j=s
        if i<0 or '1' in w[i:]:
            return False
        return test.end[j]
    return build((0,0),step,finish)

def check_witness(w,k,target):
    tape = {i+1 for i,b in enumerate(w) if b=='1'}
    for j in range(k):
        kind,p,tape,_ = raw(tape,-j)
        assert (kind,p)==("return",-j-1)
    right = max(tape, default=-k)
    bits = [int(i in tape) for i in range(-k+1,right+1)]
    assert target.end[target.read(0,bits)]

def literal_classes(word, depth):
    """All successful producer endpoint classes along a single unedited raw run."""
    tape = {i+1 for i,b in enumerate(word) if int(b)}
    classes = []
    for t in range(depth+1):
        ep = []
        kind,_,tape,_ = raw(tape, -t, ordinary=ep)
        if kind == "halt":
            break
        classes.append({tuple(ep[:i+1]) for i,y in enumerate(ep) if y+4 in ep})
    return classes

def raw_sample(depth):
    # A shortest written tape may have trailing zeros. Every tape of support
    # <= 8 lies in the following list exactly once.
    return {bits:literal_classes(bits,depth) for bits in product((0,1),repeat=8)}

def classify(target,maxk,oracle=(),E=None):
    a = target
    table = []
    deepest = ""
    for k in range(1,maxk+1):
        a = inverse(a)
        for bits, hits in oracle:
            assert a.end[a.read(0,bits)] == (k < len(hits) and E in hits[k])
        w = a.witness()
        if w is None:
            break
        check_witness(w,k,target)
        deepest = w
        table.append(len(a.delta))
    return table,deepest

def control():
    checked = 0
    for n in range(10):
        for bits in product((0,1),repeat=n):
            tape={i+1 for i,b in enumerate(bits) if b}
            kind,_,out,_=raw(tape)
            s=START
            written=[]
            for b in bits+(0,)*6:
                s,buf=emit(s,b)
                if s is None: break
                written.extend(buf)
            assert (s==COPY)==(kind=="return")
            if kind=="return":
                assert {j for j,b in enumerate(written) if b} == out
            checked+=1
    return checked

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth",type=int,default=11)
    parser.add_argument("--span",type=int,default=18)
    args=parser.parse_args()
    assert args.depth>=1
    print("raw/transducer finite words:",control())
    normalized_gaps=set()
    whole_classes=[]
    partial_counts={}
    writer_counts={}
    sample=raw_sample(args.depth)
    totals=[0]*(1+args.depth)
    for y in range(3,args.span+1):
        counts=[0]*(1+args.depth)
        rows=[]
        for E in endpoint_hits(y):
            normalized_gaps.add(tuple(b-a for a,b in zip(E,E[1:]))+(4,))
            target=producer(E)
            options=[]
            for name,lo,hi in (("inherit",0,y-4),("partial",y-3,y+3),("whole",y+4,None)):
                word=inverse_at_fold(target,lo,hi).witness()
                if word is None:
                    continue
                options.append(name)
                t={i+1 for i,b in enumerate(word) if b=="1"}
                ep=[]
                kind,_,_,f=raw(t,0,ordinary=ep)
                assert kind=="return" and lo <= f+1 and (hi is None or f+1<=hi)
                if name=="whole":
                    yy=y-1
                    assert [v for v in ep if yy-3<=v<=yy+7]==[yy-3,yy,yy+7]
            if "whole" in options:
                whole_classes.append(E)
            if "partial" in options:
                for offset in range(-3,4):
                    if inverse_at_fold(target,y+offset,y+offset).witness() is not None:
                        partial_counts[offset]=partial_counts.get(offset,0)+1
            key="/".join(options)
            writer_counts[key]=writer_counts.get(key,0)+1
            levels,w=classify(target,args.depth,sample.items(),E)
            depth=len(levels)
            counts[0]+=1
            for j in range(1,depth+1): counts[j]+=1
            rows.append((E,depth))
        totals=[a+b for a,b in zip(totals,counts)]
        print("span",y,"survivors",*counts,flush=True)
        if rows:
            print("endpoint depths", " ".join(",".join(map(str,E))+"="+str(d) for E,d in rows),flush=True)
    print("total survivors",*totals)
    print("immediate-parent writer types",sorted(writer_counts.items()))
    print("classes allowing full immediate overwrite",whole_classes)
    print("partial fold offsets and class counts",sorted(partial_counts.items()))
    for exact in (False,True):
        levels,w=classify(concrete("110111101110",exact),args.depth)
        print("specific","finite support" if exact else "prefix",len(levels),"shortest deepest seed",repr(w))
    if args.depth>=11 and args.span==18:
        assert totals[:12] == [82,82,72,60,49,26,22,4,2,1,1,0]
        blank=literal_classes((),10)
        assert len(blank)==11
        pairs=[(i,E) for i,row in enumerate(blank) for E in sorted(row)]
        assert pairs==[(8,(3,9))]
        E=(3,9)
        left={s for s in range(9) if not ((s==0)^(s in E)^(s+3 in E))}
        assert raw(left,-1,9)[:2]==("at","A")
        print("blank producer trips 0..10: one pair at trip 8, span 9, E=(3,9), first arrival A")
        levels,seed=classify(producer((7,12,18)),11)
        assert len(levels)==10 and seed=="10100101"
        t={i+1 for i,b in enumerate(seed) if b=="1"}
        fs=[]
        for j in range(12):
            ep=[]
            kind,_,t,f=raw(t,-j,ordinary=ep)
            assert kind=="return"
            if j==10:
                assert 22 in ep and tuple(p for p in ep if p<=18)==(7,12,18)
            fs.append(f)
        assert fs==[4,0,7,-2,10,-4,12,14,-7,16,18,-10]
        assert raw(t,-12)[:2]==("halt",9)
        print("depth-10 seed 10100101, absolute folds",*fs,"then F0 at 9")
        target="11011110111"
        exact_tape={i+1 for i,b in enumerate(target) if b=="1"}
        genealogy=[]
        for k in range(1,5):
            hits=[]
            for bits in product((0,1),repeat=len(target)-k):
                t={i+k+1 for i,b in enumerate(bits) if b}
                for j in range(k):
                    kind,_,t,_=raw(t,k-j)
                    if kind!="return":
                        break
                else:
                    if t==exact_tape:
                        hits.append("".join(map(str,bits)).rstrip("0"))
            genealogy.append(hits)
        assert genealogy==[["0011110111"],["111000111"],["01000111"],[]]
        print("fixed tape all ancestor words by depth",genealogy)
        print("independent raw classifications sampled 256 finite-support seeds")
        assert whole_classes==[(4,9,15),(7,12,18)]
        assert partial_counts=={-1:11,-2:2}
        assert writer_counts=={"inherit":69,"inherit/partial":11,"inherit/partial/whole":2}
        for gaps in sorted(normalized_gaps):
            lens,_=classify(gap_family(gaps),11)
            assert len(lens)==11
        assert len(normalized_gaps)==27
        print("27 gap patterns with arbitrary first endpoint all admit 11 ancestors as producer patterns")
        # Drop the span cutoff. Recompute a shortest depth-24 ancestor of the
        # entire family of successful producers with first three endpoints
        # q,q+5,q+9 (no cap on q). Confirm the full run independently.
        levels,seed=classify(gap_family((5,4)),24)
        assert seed=="101010101010000000011100011100000111" and levels[-1]==31887
        print("unbounded first-gap minimized states at depth 24",levels[-1])
        t={i+1 for i,b in enumerate(seed) if b=="1"}
        for j in range(26):
            ep=[]
            kind,_,t,f=raw(t,-j,ordinary=ep)
            assert kind=="return"
            if j==24: assert ep[:3]==[52,57,61] and f==38
            if j==25: assert f==-24
        assert raw(t,-26)[:2]==("halt",34)
        print("unbounded first-gap depth-24 seed",seed,"producer endpoints 52,57,61; F0 at 34")

    print("All witnesses are synthetic; blank-tape reachability is unproved.")

def extended_census():
    """All spanned D classes 19..30, unrestricted ancestor words and folds."""
    expected = [(37,8),(54,12),(80,11),(118,13),(167,17),(247,16),
                (360,15),(523,18),(758,23),(1114,20),(1615,29),(2351,30)]
    counted = 82  # separately checked in the requested 3..18 census above
    print("extended census: span, number of D tuples, greatest certified ancestry depth")
    for y, reference in enumerate(expected,19):
        count = last = 0
        for E in endpoint_hits(y):
            count += 1
            a = producer(E)
            for depth in range(1,32):
                a = inverse(a)
                # build() creates only reachable states before minimization.
                # Thus any accepting state certifies nonemptiness.
                if not any(a.end):
                    last = max(last, depth-1)
                    break
            else:
                raise AssertionError(("survivor at depth 31", E))
        assert (count,last) == reference
        counted += count
        print(y,count,last,flush=True)
    assert counted == 7506
    earlier = literal_classes((),30)
    assert len(earlier) == 31
    outputs = []
    for i,families in enumerate(earlier):
        for E in sorted(families):
            y = E[-1]
            if y<=30:
                left = {p for p in range(y) if not ((p==0)^(p in E)^(p+3 in E))}
                result = raw(left,-1,y)[:2]
                assert result == ("at","A")
                outputs.append((i,E))
    assert len(outputs) == 7 and sum(map(len,earlier)) == 9
    print("spans <=30: 7506 D tuples, all empty at depth 31.")
    print("blank trips 0..30: 9 pairs; 7 of span <=30 all give A:", outputs)


if __name__=="__main__":
    main()
    extended_census()
