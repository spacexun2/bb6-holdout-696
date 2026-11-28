"""Check exact lifting by one cell and test a finite quotient across widths."""

from collections import defaultdict, deque
from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from replacement_probe import generate_graph, seed, visit


def bit(word, j):
    return (word >> j) & 1


def direct(phase, value, width, rows):
    keep = (1 << width)-1
    return tuple(visit(phase,value,width,rows,keep))


def lift_step(phase, low, high, width, rows):
    if high:
        yield (phase,low), ("fringe",width+2)
    straddles = high and bit(low,width-1)
    for (next_phase,after),(kind,arg) in direct(phase,low,width,rows):
        if kind == "fringe":
            if straddles:
                yield (next_phase,after), ("shallow",width+1)
        elif not straddles:
            if kind == "shallow":
                top = high ^ (bit(low,width-3) if arg <= width-2 else 0)
            elif phase in (6,18):
                top = bit(low,width-2) ^ bit(low,width-5)
            else:
                top = high ^ bit(low,width-3)
            yield (next_phase,after | (top << width)), (kind,arg)


def exhaustive(rows):
    tested = 0
    for width in range(5,12):
        keep = (1 << width)-1
        for phase in range(5,19):
            for value in range(1 << (width+1)):
                lifted = set(lift_step(phase,value & keep,value >> width,width,rows))
                assert lifted == set(direct(phase,value,width+1,rows))
                tested += 1
    print(f"Exact one-cell lifting checked on {tested:,} width/phase/mask cases.")


def observation(phase, word, width, sample, firsts):
    gap = width-word.bit_length()+1 if word else width+1+firsts[phase]
    return phase, word >> (width-sample), gap % 3


def observed_graph(width, sample, initial, rows, firsts, outgoing, deadline):
    start = (5, initial & ((1 << width)-1))
    pending = [start]
    seen = {start}
    for s in pending:
        assert monotonic() < deadline and len(seen) <= 18_000
        old = observation(*s,width,sample,firsts)
        for t,(kind,arg) in direct(*s,width,rows):
            if t not in seen:
                seen.add(t)
                pending.append(t)
            new = observation(*t,width,sample,firsts)
            margin = min(width-arg,2) if kind == "shallow" else 0
            outgoing[old].add((new, kind, margin))
    return observation(*start,width,sample,firsts), bit(initial,width)


def extend_observation(previous, outer, sample):
    phase,tail,gap = previous
    return phase, (tail >> 1) | (outer << (sample-1)), (1 if outer else (gap+1) % 3)


def lifted_observations(src, outer, sample, outgoing):
    phase,old_bits,_ = src
    def old_bit(j):
        return bit(old_bits,sample-j)
    if outer:
        yield (src,0), ("fringe",0)
    straddles = outer and old_bit(1)
    for target,kind,margin in outgoing[src]:
        if kind == "fringe":
            if straddles:
                yield (target,0), ("shallow",0)
        elif not straddles:
            if kind == "shallow":
                extra = outer ^ (old_bit(3) if margin >= 2 else 0)
                yield (target,extra), ("shallow",min(margin+1,2))
            else:
                extra = old_bit(2) ^ old_bit(5) if phase in (6,18) else outer ^ old_bit(3)
                yield (target,extra), ("active",0)


def projected_lift(roots,sample,outgoing):
    todo = deque(roots)
    seen = {s:None for s in roots}
    edges = defaultdict(set)
    while todo:
        row,outer = src = todo.popleft()
        if outer and row[-1] == 2:
            trace = []
            cursor = src
            while seen[cursor] is not None:
                older,label = seen[cursor]
                trace.append((older,label,cursor))
                cursor = older
            return len(seen),None,list(reversed(trace))
        for target,edge in sorted(lifted_observations(row,outer,sample,outgoing)):
            if target not in seen:
                todo.append(target)
                seen[target] = src,edge
            edges[extend_observation(*src,sample)].add((extend_observation(*target,sample),*edge))
    return len(seen),edges,None


def finite_quotient(rows):
    sizes = (9,24,48,64,96,128,192,256,384)
    deadline = monotonic()+50
    initial = seed(rows,max(sizes)+1)
    firsts = [w.index("0") for w,_,_ in rows]
    for sample in (5,7,9):
        union = defaultdict(set)
        roots = []
        for width in sizes:
            each = defaultdict(set)
            starting = observed_graph(width,sample,initial,rows,firsts,each,deadline)
            _,_,bad = projected_lift([starting],sample,each)
            assert bad is None
            roots.append(starting)
            for src,edges in each.items():
                union[src].update(edges)
        count,edges,bad = projected_lift(roots,sample,union)
        if bad is None:
            print(f"Union over widths, {sample} boundary bits: {count} product states, "
                  f"safe next quotient of {len(edges)} observations.")
        else:
            print(f"Union over widths, {sample} boundary bits: admits a type-2 gap "
                  f"in {len(bad)} moves ({count} product states).")
            if sample == 5:
                for a,label,b in bad:
                    print(" ",a,label,b)


def main():
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    exhaustive(rows)
    finite_quotient(rows)


if __name__ == "__main__":
    main()
