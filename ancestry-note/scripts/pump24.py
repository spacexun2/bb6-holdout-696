"""Sharp 24-ancestor thresholds for E=(q,q+5), next endpoint q+9.
Run with Python 3. No repository or external dependencies. A fresh input word
gives cells 1,2,... after the seed head; all other cells initially hold 0.
Synthetic seeds in this file have unproved blank-tape reachability.
"""
from collections import deque
from functools import lru_cache
from itertools import product
import sys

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

FORBIDDEN = ("000","0100","001110")
def good_language():
    proper = {w[:i] for w in FORBIDDEN for i in range(len(w))}
    def transition(s,b):
        if s is None:
            return None
        w = s[0]+str(b)
        if any(w.endswith(p) for p in FORBIDDEN):
            return None
        return max((p for p in proper if w.endswith(p)), key=len), b
    return build(("",1),transition,lambda s:s is not None and s[1]==1)

def intersection_witness(a,g):
    start = (0,0)
    queue = deque([start])
    prev = {start:None}
    while queue:
        u,v = state = queue.popleft()
        if a.end[u] and g.end[v]:
            bits = []
            while prev[state] is not None:
                state,b=prev[state]
                bits.append(b)
            return ''.join(map(str,reversed(bits)))
        for b in (0,1):
            t = a.delta[u][b],g.delta[v][b]
            if t not in prev:
                prev[t]=(state,b)
                queue.append(t)
    return None

def pipeline_step(states,bit):
    emitted = (bit,)
    result = []
    for state in states:
        block = []
        for b in emitted:
            state,out=emit(state,b)
            assert state is not None
            block.extend(out)
        result.append(state)
        emitted=block
    return tuple(result),tuple(emitted)

def raw_check(w,q,depth=24,require_good=False):
    y=q+5
    t={i+1 for i,b in enumerate(w) if b=="1"}
    for j in range(depth):
        if require_good:
            frame="".join(str(int(i in t)) for i in range(-j+1,max(t,default=-j)+1))
            assert all(factor not in frame for factor in FORBIDDEN)
        kind,_,t,_=raw(t,-j)
        assert kind=="return"
    before="".join(str(int(i in t)) for i in range(1-depth,max(t)+1))
    ends=[]
    kind,_,t,_=raw(t,-depth,ordinary=ends)
    assert kind=="return" and ends[:3]==[q,y,y+4]
    kind,_,t,_=raw(t,-depth-1)
    assert kind=="return"
    assert raw(t,-depth-2)[:2]==("halt",y-depth+1)
    return before

def pump(u,v,q,lead,is_good,g,depth=24):
    states=(START,)*depth
    output=[]
    for ch in u:
        states,chunk=pipeline_step(states,int(ch))
        output.extend(chunk)
    assert output==[1]*lead
    assert pipeline_step(states,1)==(states,(1,))
    body=raw_check(u+v,q,depth,is_good)
    assert body.startswith('1'*(q-1)+'0')
    assert lead<q
    if is_good:
        # The complete DFA state after U is fixed under every extra 1,
        # or orbit of those states always accepts the same V.
        s=g.read(0,map(int,u));seen=set()
        while s not in seen:
            seen.add(s)
            assert g.end[g.read(s,map(int,v))]
            s=g.delta[s][1]
    for n in (1,2,3,7,31,128):
        grow=raw_check(u+'1'*n+v,q+n,depth,is_good)
        assert grow==body[:lead]+'1'*n+body[lead:]
    print("G pump" if is_good else "unrestricted pump",
          "depth",depth,"U="+u,"V="+v,"emitted leading ones",lead,"q="+str(q)+"+n")

def early_blank():
    tape=set()
    for j in range(30):
        ends=[]
        kind,_,tape,_=raw(tape,-j,ordinary=ends)
        assert kind=="return"
        if len(ends)>=3:
            q=ends[0]
            assert ends[:3]!=[q,q+5,q+9]
    print("blank trips 0..29: zero producers with first endpoint gaps 5,4")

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

def good_filter(g):
    # Acceptance refers to the canonical last 1. Allow arbitrary trailing zeros
    # as padding even when the resulting padded word contains a forbidden factor.
    pad=build((0,True),lambda s,b:(g.delta[s[0]][b],
              g.end[g.delta[s[0]][b]] if b else s[1]),lambda s:s[1])
    def filtered(a):
        return build((0,0),lambda s,b:(a.delta[s[0]][b],pad.delta[s[1]][b]),
                     lambda s:a.end[s[0]] and pad.end[s[1]])
    return filtered

def boundary30(g):
    filtered=good_filter(g)
    found=[]
    for q in range(70,84):
        a=filtered(producer((q,q+5)))
        for k in range(1,31):
            a=filtered(inverse(a))
            if not any(a.end):
                break
        w=a.witness()
        if w is None:
            assert q<=80 and k==26
        else:
            assert k==30
            raw_check(w,q,30,True)
            found.append(q)
    assert found==[81,82,83]
    print("q=70..83 with G enforced every generation: 70..80 first empty at 26; 81..83 survive 30")

def rebuild_30(g):
    filtered=good_filter(g)
    a=filtered(gap_family((5,4)))
    for _ in range(30):
        a=filtered(inverse(a))
    assert len(a.delta)==110731
    assert a.witness()=="01011101010110010101101111011100101111011110111001011110111"
    print("depth 30 recursively G-restricted variable-q minimum DFA states",len(a.delta))

def main():
    g=good_language()
    specific={}
    unrestricted=[set() for _ in range(25)]
    geometric=[set() for _ in range(25)]
    for q in range(3,73):
        a=producer((q,q+5))
        for k in range(25):
            if not any(a.end):
                break
            unrestricted[k].add(q)
            gw=intersection_witness(a,g)
            if gw is not None:
                geometric[k].add(q)
                if k==24:
                    raw_check(gw,q)
                    specific[q]=gw
            if k<24:
                a=inverse(a)
    m1=[min(v) for v in unrestricted]
    m2=[min(v) for v in geometric]
    gaps={i:sorted(set(range(m2[i],73))-v) for i,v in enumerate(geometric)
          if len(v)!=73-m2[i]}
    assert all(v==set(range(t,73)) for v,t in zip(unrestricted,m1))
    assert m1==[3,3,3,3,5,12,12,18,18,19,24,25,25,25,31,37,40,40,40,49,49,49,49,50,52]
    assert m2==[3,3,5,14,14,20,20,26,30,33,33,39,40,40,52,52,52,57,58,58,64,64,65,70,70]
    assert gaps=={2:[6,7,9,12],3:[16],4:[16],9:[35],10:[35],12:[42],13:[42],15:[54],16:[54]}
    print("q=3..72 depth 0..24 unrestricted minima",*m1)
    print("q=3..72 depth 0..24 G minima",*m2)
    print("G holes above minima",gaps)
    print("q=3..72, exactly 24 ancestors: unrestricted positives 52..72, G positives 70..72")
    print("G boundary witnesses",specific)
    pump("101010101010000000011100011100","000111",52,51,False,g)
    pump("10111100110111011100110010110111010110101100111","1011110111",73,71,True,g)
    early_blank()
    seed30="01011101010110010101101111011100101111011110111001011110111"
    raw_check(seed30,81,30,True)
    boundary30(g)
    print("30 prior returns: G seed",seed30,"q=81, F0 at 57")
    pump("0101110101011001010110111101110010111101111011100111","1011110111",
         84,82,True,g,depth=30)
    if "--rebuild30" in sys.argv:
        rebuild_30(g)
    print("For all q>=3 at depth 24: unrestricted iff q>=52; G iff q>=70.")
    print("For all q>=3 at depths 26..30: G iff q>=81.")
    print("All constructed tapes are synthetic; blank-tape reachability is unproved.")

if __name__=="__main__":
    main()
