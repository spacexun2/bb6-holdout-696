"""Exact regular forward images of recorded fresh words of BB(6) #696.

Run as python image_filtration.py (standard library only). DFA languages contain
whole words, including the literal historical record; no right padding is
implicitly stripped. The empty word encodes the blank seed. A successful trip
adds at least one recorded cell. Witnesses outside the actual blank orbit are
synthetic; blank-tape reachability is unproved.
"""
from collections import defaultdict, deque
from itertools import product

RAW = '1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB'
RULES = tuple(row[k:k+3] for row in RAW.split('_') for k in (0, 3))
BAD = ('000', '001110', '0100')
START = ('S', 0)
COPY = ('C', 0)


def raw(word):
    tape = {j for j, s in enumerate(word, 1) if s == '1'}
    p, state, record = 0, 'A', len(word)
    while p != -1:
        ins = RULES[2 * (ord(state)-65) + (p in tape)]
        if ins == '---':
            return None
        if ins[0] == '1':
            tape.add(p)
        else:
            tape.discard(p)
        p += 1 if ins[1] == 'R' else -1
        state = ins[2]
        record = max(record, p)
    assert state == 'A'
    return ''.join('1' if j in tape else '0' for j in range(record+1))


def edge(q, b):
    mode, a = q
    if mode == 'C': return COPY, b
    if mode == 'S': return (COPY, str(1-a)+'1') if b == '0' else (('O', a), '')
    if mode == 'O': return (('T' if b == '0' else 'E', a), '')
    if mode == 'T': return (None, '') if b == '0' else (('S', 1), str(a)+'11')
    if mode == 'E': return (START, str(1-a)+'11') if b == '0' else (('L', 0), str(a))
    assert mode == 'L'
    return (START, '011') if b == '0' else (q, '1')


def end(q):
    out = ''
    for _ in range(2):
        if q is None or q == COPY: break
        q, part = edge(q, '0')
        out += part
    assert q is None or q == COPY
    return None if q is None else out


def transduce(word):
    q, parts = START, []
    for b in word:
        q, part = edge(q, b)
        if q is None: return None
        parts.append(part)
    suffix = end(q)
    return None if suffix is None else ''.join(parts)+suffix


class DFA:
    def __init__(self, go, accept, start=0):
        self.go, self.accept, self.start = go, accept, start

    def contains(self, word):
        q = self.start
        for b in word: q = self.go[q][int(b)]
        return self.accept[q]


def reachable(start, step, accepted):
    states = [start]
    ids = {start: 0}
    go, accept = [], []
    for q in states:
        row = []
        for b in '01':
            v = step(q, b)
            if v not in ids:
                ids[v] = len(states)
                states.append(v)
            row.append(ids[v])
        go.append(tuple(row))
        accept.append(bool(accepted(q)))
    return DFA(go, accept)


def minimize(d):
    classes = [int(a) for a in d.accept]
    while True:
        labels, updated = {}, []
        for i, (a, b) in enumerate(d.go):
            key = (classes[i], classes[a], classes[b])
            updated.append(labels.setdefault(key, len(labels)))
        if updated == classes: break
        classes = updated
    reps = {c: i for i, c in enumerate(classes)}
    return DFA([tuple(classes[v] for v in d.go[reps[i]]) for i in range(len(reps))],
               [d.accept[reps[i]] for i in range(len(reps))], classes[d.start])


def good_language():
    prefixes = {w[:j] for w in BAD for j in range(len(w))}
    def step(state, b):
        if state is None: return None
        left, _ = state
        current = left+b
        if any(current.endswith(w) for w in BAD): return None
        return max((p for p in prefixes if current.endswith(p)), key=len), b
    return minimize(reachable(('', ''), step, lambda q: q is not None and q[1]!='0'))


def fatal_language():
    return minimize(reachable(START, lambda q,b: None if q is None else edge(q,b)[0],
                              lambda q: q is None or end(q) is None))


def shortest(a, b, predicate):
    start = a.start, b.start
    prev = {start: None}
    queue = deque([start])
    while queue:
        u = v, w = queue.popleft()
        if predicate(a.accept[v], b.accept[w]):
            bits = []
            while prev[u] is not None:
                u, bit = prev[u]; bits.append(bit)
            return ''.join(reversed(bits))
        for i, bit in enumerate('01'):
            t = a.go[v][i], b.go[w][i]
            if t not in prev:
                prev[t] = u, bit
                queue.append(t)
    return None


def image(d):
    """Project accepting input paths through the transducer, add blank, determinize.

    Each NFA edge label is either epsilon or a single output cell. Only DFA
    states which can reach an accepting state need be included in the product.
    Fresh zero or emitted word never identifies or forgets the historical end.
    """
    incoming = defaultdict(list)
    for u, row in enumerate(d.go):
        for v in row: incoming[v].append(u)
    live = {i for i, v in enumerate(d.accept) if v}
    todo = list(live)
    for u in todo:
        for v in incoming[u]:
            if v not in live:
                live.add(v); todo.append(v)

    edges = []
    def node():
        edges.append([set(), set(), set()])
        return len(edges)-1
    nstart, final, product_start = node(), node(), node()
    edges[nstart][2].update((final, product_start))
    tails = {}
    def emit(src, bits, dst):
        if not bits:
            edges[src][2].add(dst)
            return
        for b in reversed(bits[1:]):
            key = b, dst
            if key not in tails:
                tails[key] = node(); edges[tails[key]][int(b)].add(dst)
            dst = tails[key]
        edges[src][int(bits[0])].add(dst)
    pairs = [(START,d.start)]
    ids = {pairs[0]: product_start}
    for q, u in pairs:
        src = ids[q,u]
        if d.accept[u]:
            last = end(q)
            if last is not None: emit(src, last, final)
        for i, b in enumerate('01'):
            v, (p, out) = d.go[u][i], edge(q, b)
            if p is None or v not in live: continue
            if (p,v) not in ids:
                ids[p,v] = node(); pairs.append((p,v))
            emit(src, out, ids[p,v])
    # Co-trim after composition. Epsilon closures and nondeterministic sets use
    # integer bitsets; the empty subset supplies the complete DFA dead state.
    reverse = defaultdict(list)
    for i, row in enumerate(edges):
        for destinations in row:
            for j in destinations: reverse[j].append(i)
    keep = {final}; ordered = [final]
    for i in ordered:
        for j in reverse[i]:
            if j not in keep:
                keep.add(j); ordered.append(j)
    dense = {v:i for i,v in enumerate(ordered)}
    edges = [[[dense[j] for j in group if j in keep] for group in edges[i]] for i in ordered]
    def closure(i):
        visited = 1 << i; pending = [i]
        for u in pending:
            for v in edges[u][2]:
                if not (visited>>v)&1:
                    visited |= 1 << v; pending.append(v)
        return visited
    eps = [closure(i) for i in range(len(edges))]
    jump = []
    for row in edges:
        pair = []
        for destinations in row[:2]:
            mask = 0
            for v in destinations: mask |= eps[v]
            pair.append(mask)
        jump.append(pair)
    def move(mask, b):
        result, column = 0, int(b)
        while mask:
            bit = mask & -mask
            result |= jump[bit.bit_length()-1][column]; mask ^= bit
        return result
    dfa = reachable(eps[dense[nstart]], move, lambda mask: mask & 1)
    return minimize(dfa)


def d_classes(max_y):
    # Raw one-sided first arrival for every possible separated ordinary set.
    # Include the previously excluded y-3 cases as an independent control.
    result=[]
    for y in range(3,max_y+1):
        def extend(endpoints):
            lo = endpoints[-1]+3 if endpoints else 3
            for v in range(lo,y-2):
                yield from extend(endpoints+(v,))
            if lo <= y: yield endpoints+(y,)
        for E in extend(()):
            ones={s for s in range(y) if not ((s==0)^(s in E)^(s+3 in E))}
            p,state=-1,'A'
            for _ in range(50000):
                if p==y:
                    if state=='D': result.append(E)
                    break
                code=RULES[2*(ord(state)-65)+(p in ones)]
                if code=='---': break
                if code[0]=='0': ones.discard(p)
                else: ones.add(p)
                p+=1 if code[1]=='R' else -1
                state=code[2]
            else: raise RuntimeError('undecided first-arrival class')
    return result

def prefix_words(E):
    words=['']; last=0
    for e in E+(E[-1]+4,):
        distance=e-last
        atoms=['101'*t+'1'*(distance-3*t-1)+'0' for t in range(distance//3)]
        words=[a+b for a in words for b in atoms]
        last=e
    return words

def viable_classes(d, families, f):
    # Pair an arbitrary input suffix with the terminal fold/success language
    # of the raw scanner starting immediately after the required last ordinary.
    nf=len(f.go)
    rev=[[] for _ in range(len(d.go)*nf)]
    found=set()
    for i in range(len(d.go)):
        for j in range(nf):
            u=i*nf+j
            if d.accept[i] and not f.accept[j]: found.add(u)
            for b in range(2): rev[d.go[i][b]*nf+f.go[j][b]].append(u)
    todo=list(found)
    for u in todo:
        for v in rev[u]:
            if v not in found:
                found.add(v);todo.append(v)
    def available(p):
        q=d.start
        for b in p[:-1]: q=d.go[q][int(b)]
        assert p[-1]=='0'
        # Recording can stop at the last one of a required ordinary atom.
        return d.accept[q] or d.go[q][0]*nf+f.start in found
    return tuple(E for E,words in families.items() if any(available(p) for p in words))


def main():
    checks = 0
    for n in range(13):
        for bits in product('01', repeat=n):
            w = ''.join(bits)
            assert raw(w) == transduce(w)
            checks += 1
    print(f'raw trip vs transducer, whole words: {checks}')
    g, fatal = good_language(), fatal_language()
    families = {E: prefix_words(E) for E in d_classes(18)}
    print('depth | minimal DFA states | shortest immediately fatal word | length | surviving D classes (span <=18 / =18)')
    # Exhaustive independent validation of exact images: words of length <=M
    # can only have parents of length <M. Enumerate all such raw parents, then
    # iterate exact target sets with blank reinsertion. No padding or caps.
    M = 12
    universe = [''.join(p) for n in range(M+1) for p in product('01', repeat=n)]
    expected = {w for w in universe if (not w or w.endswith('1')) and not any(s in w for s in BAD)}
    raw_success = {w: raw(w) for w in universe}
    blank_prefix, w = set(), ''
    while w is not None and len(w) <= M:
        blank_prefix.add(w); w = raw_success[w]
    current = g
    for k in range(12):
        assert expected == {w for w in universe if current.contains(w)}
        assert {w for w in expected if len(w)<=k} == {w for w in blank_prefix if len(w)<=k}
        w = shortest(current, fatal, lambda a,b:a and b)
        assert w is not None and raw(w) is None
        viable = viable_classes(current, families, fatal)
        print(f'{k} | {len(current.go)} | {w} | {len(w)} | {len(viable)}/{sum(E[-1]==18 for E in viable)}', flush=True)
        if k < 11:
            next_dfa = image(current)
            assert shortest(next_dfa, current, lambda a,b:a and not b) is None
            expected = {''} | {raw_success[u] for u in expected if raw_success[u] is not None and len(raw_success[u]) <= M}
            current = next_dfa
    print(f'exact image checks against the raw table: {len(universe)} words per depth, 0..11')

if __name__ == '__main__':
    main()
