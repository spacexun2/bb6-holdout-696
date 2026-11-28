"""Measure lost correlations when composing one-cell boundary quotients."""

from dataclasses import dataclass
from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from band_extension import bit, direct, extend_observation, observation
from replacement_probe import generate_graph, seed


STATE_LIMIT = 70_000


@dataclass
class Graph:
    labels: list
    arcs: list
    root: int = 0


def summarize(width, visible, initial, rows, horizon):
    firsts = [word.index("0") for word,_,_ in rows]
    pending = [(5,initial % (1 << width),0)]
    index = {pending[0]:0}
    edges = []
    for phase,value,age in pending:
        arcs = []
        for (i,v),(kind,arg) in direct(phase,value,width,rows):
            next_age = min(age+(kind == "active"),horizon)
            target = i,v,next_age
            if target not in index:
                index[target] = len(pending)
                pending.append(target)
            margin = min(width-arg,2) if kind == "shallow" else 0
            arcs.append((index[target],kind,margin))
        edges.append(arcs)
    labels = [(*observation(phase,value,width,visible,firsts),age)
              for phase,value,age in pending]
    return Graph(labels,edges)


def groups(values):
    assign = {}
    return [assign.setdefault(v,len(assign)) for v in values]


def quotient(graph, depth):
    classes = groups(graph.labels)
    for _ in range(depth):
        refined = groups((classes[u],frozenset((classes[v],k,d) for v,k,d in edges))
                         for u,edges in enumerate(graph.arcs))
        if classes == refined:
            break
        classes = refined
    labels = [None]*(max(classes)+1)
    arcs = [set() for _ in labels]
    for i,edges in enumerate(graph.arcs):
        c = classes[i]
        labels[c] = graph.labels[i]
        arcs[c].update((classes[v],k,d) for v,k,d in edges)
    return Graph(labels,arcs,classes[graph.root])


def lift(graph, outer, visible, deadline):
    def labeled(state):
        u,e = state
        return (*extend_observation(graph.labels[u][:3],e,visible),graph.labels[u][3])

    pending = [(graph.root,outer)]
    index = {pending[0]:0}
    edges = []
    for u,e in pending:
        if len(pending) > STATE_LIMIT or monotonic() > deadline:
            return "budget",len(pending)
        phase,mask,distance,_ = graph.labels[u]
        if e and distance == 2:
            return "unsafe quotient",len(pending)
        def near(j):
            return bit(mask,visible-j)
        cross = e and near(1)
        moves = [((u,0),"fringe",0)] if e else []
        for dst,kind,margin in graph.arcs[u]:
            if kind == "fringe":
                if cross:
                    moves.append(((dst,0),"shallow",0))
            elif not cross:
                if kind == "shallow":
                    extra = e ^ (near(3) if margin == 2 else 0)
                    moves.append(((dst,extra),kind,min(margin+1,2)))
                else:
                    extra = near(2) ^ near(5) if phase in (6,18) else e ^ near(3)
                    moves.append(((dst,extra),kind,0))
        arcs = []
        for target,kind,margin in moves:
            if target not in index:
                index[target] = len(pending)
                pending.append(target)
            arcs.append((index[target],kind,margin))
        edges.append(arcs)
    return Graph(list(map(labeled,pending)),edges),len(pending)


def extend(initial, rows, visible, depth, horizon, deadline):
    width = 96
    graph = quotient(summarize(width,visible,initial,rows,horizon),depth)
    while width < 145:
        new,count = lift(graph,bit(initial,width),visible,deadline)
        width += 1
        if isinstance(new,str):
            print(f"({visible} bits, {depth} lookahead, age cap {horizon}) "
                  f"{new} at width {width} after {count:,} lifted states.",flush=True)
            return
        graph = quotient(new,depth)
    print(f"({visible} bits, {depth} lookahead, age cap {horizon}) "
          f"safe through width {width}, {len(graph.labels):,} states.",flush=True)


def main():
    deadline = monotonic()+70
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    initial = seed(rows,384)
    for width in (96,192,384):
        graph = summarize(width,5,initial,rows,0)
        sizes = [len(quotient(graph,d).labels) for d in (0,1,2,4,8,32)]
        print(f"Width {width}, {len(graph.labels):,} exact states. "
              f"Refined observation counts at depths 0,1,2,4,8,32: {sizes}.",flush=True)
    for visible,depth,horizon in ((5,0,0),(5,3,0),(5,6,0),(5,0,896),(9,0,896)):
        extend(initial,rows,visible,depth,horizon,deadline)


if __name__ == "__main__":
    main()
