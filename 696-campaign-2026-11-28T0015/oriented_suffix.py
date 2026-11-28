"""Two more late suffix cells, conditional only on the left orientation guard."""

import argparse
from collections import Counter, deque
from pathlib import Path

from A.suffix_probe import Budget, RULES, visit
from check_reset import checkpoints
from late_suffix import final_run, fixed_orientation_length
from wide_suffix import graph, lines, save


def earliest_word():
    hit = []

    def observe(k, steps, tape, lo, hi):
        if k == 3966:
            assert steps == 8_803_587 and hi-lo == 4_106 and tape[lo+1]
            hit.append("".join(map(str,tape[hi-120:hi+1])))

    for _ in checkpoints(3966,observe):
        pass
    return hit[0]


def generate_graph():
    wide = {w:i for i,(w,_) in enumerate(graph())}
    seed = earliest_word()
    seen = {seed:0}
    pending = deque([seed])
    rows = []
    budget = Budget()
    while pending:
        w = pending.popleft()
        i = seen[w]
        first = w.index("0")
        assert first <= 8
        assert fixed_orientation_length(w)>=116
        modes = "A" + ("B" if first%3 != 1 else "") + ("D" if first%3 != 0 else "")
        edges = []
        for q in "ABD":
            if q not in modes:
                edges.append(None)
                continue
            trace = []
            visit_result = visit(w,q,budget,trace=trace)
            assert visit_result.kind == "exit" and visit_result.growth in (0,2)
            assert len(trace) == visit_result.steps
            writes = {p:RULES[2*(ord(state)-65)+read][0] for p,state,read in trace}
            ceded = "".join(str(writes.get(p,int(w[p]))) for p in range(visit_result.growth))
            expected_state = "A" if i==4 and q=="A" else "ECEECBEEBEBBBEECECC"[i]
            expected_bits = "01" if i==4 and q=="A" else "11" if i in (3,6,18) else ""
            assert (visit_result.state,ceded) == (expected_state,expected_bits)
            next_word = visit_result.window
            if next_word not in seen:
                assert len(seen)<32
                seen[next_word]=len(seen)
                pending.append(next_word)
            edges.append((seen[next_word],visit_result.growth))
        core = wide[w[2:]]
        if core in (397,411,496):
            assert core == 397 and w.startswith("1111")
        rows.append((w,core,edges))
    assert len(rows)==19
    for i,(w,core,edges) in enumerate(rows):
        solid = w + "000"
        turn = solid.index("00")
        holes = [a for a,bit in enumerate(solid) if bit=="0"]
        if w[0]=="0":
            assert holes[1]%3==0
        if turn<=10:
            following = next(a for a in holes if a>turn+1)
            assert (following-turn-1)%3==0
        if i>=5:
            successor = {5:7,6:5,18:6}.get(i,i+1)
            assert all(edge is None or edge==(successor,2 if i in (6,18) else 0)
                       for edge in edges)
    print("Late raw 121 anchor:", seed)
    print("Oriented route:", len(rows), "windows;", sum(e is not None for _,_,es in rows for e in es),
          "admissible edges;", budget.local_steps, "local raw steps.")
    print("The recurrent 14 active visits grow the right record by four cells.")
    print("Each recurrent growth cedes two ones to the exterior, in exit E or C.")
    for i,(w,core,edges) in enumerate(rows):
        print(i, w[:6], core, w.index("0"), edges)
    return rows


def real_boundary(rows):
    table = {w:i for i,(w,_,_) in enumerate(rows)}
    counts = Counter()

    def observe(k,steps,tape,lo,hi):
        if k<3966 or tape[lo+1]==0:
            return
        p=hi-120
        i=table["".join(map(str,tape[p:hi+1]))]
        counts["normalized snapshots in graph"]+=1
        if i!=12:
            return
        counts["export vertex 12"]+=1
        q=tape.index(b"\x00\x00",lo,hi+7)
        if q!=p+1:
            counts["export vertex 12 but earlier turn"]+=1
            return
        old = [a for a in range(lo+1,q+1) if tape[a]==0]
        a = old[-2]
        mode = "B" if a==p-1 else "D" if a==p-2 else "A"
        group,left_gap = final_run(old)
        counts["vertex 12 reaches its turn in "+mode]+=1
        if left_gap==4:
            packed=all(y-x==3 for x,y in zip(group,group[1:]))
            assert not packed
            counts["vertex 12 clip has correct gap but fails word"]+=1

    for last in checkpoints(8000,observe):
        pass
    print("Late width-121 replay through step", last[1], sorted(counts.items()))


def render(dest, rows):
    body = ["def words121 : List String := ["]
    body += [f'  "{w}"' + ("," if i<len(rows)-1 else "") for i,(w,_,_) in enumerate(rows)]
    body += ["]", "", "def coreIndex : List Nat := " + str([i for _,i,_ in rows]),
             "", "def transitions121 : List (List (Option (Nat × Nat))) := ["]
    for i,(_,_,es) in enumerate(rows):
        cols = ", ".join("none" if e is None else f"some ({e[0]}, {e[1]})" for e in es)
        body.append(f"  [{cols}]" + ("," if i<len(rows)-1 else ""))
    body.append("]")
    save(dest, lines(["WideData"], body))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", type=Path)
    args = p.parse_args()
    rows = generate_graph()
    if args.lean:
        render(args.lean, rows)
    real_boundary(rows)
