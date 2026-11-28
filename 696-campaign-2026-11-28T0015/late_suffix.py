"""Refine the checked right graph after a later raw snapshot."""

import argparse
from collections import Counter, deque
from pathlib import Path
from time import monotonic

from check_reset import checkpoints
from check_trip import ZERO, raw, transduce
from wide_suffix import LANE, graph, lines, save


def later_seed():
    origin = None
    answer = {}

    def observe(k, steps, tape, lo, hi):
        nonlocal origin
        if origin is None:
            origin = lo
        if k == 3966:
            assert steps == 8_803_587 and tape[lo+1] == 1
            answer.update(word="".join(map(str,tape[hi-118:hi+1])),
                          head=lo-origin, high=hi-origin)

    for _ in checkpoints(3966, observe):
        pass
    assert answer
    return answer


def subgroup(rows, anchor, modes):
    pending = deque([anchor])
    seen = set(pending)
    failed = 0
    while pending:
        i = pending.popleft()
        for m in modes:
            kind, j, _ = rows[i][1][m]
            if kind == "fail":
                failed += 1
            elif j not in seen:
                seen.add(j)
                pending.append(j)
    return sorted(seen), failed


def fixed_orientation_length(word):
    holes = [j for j, x in enumerate(word) if x == "0"]
    return next((b for a,b in zip(holes, holes[1:]) if (b-a) % 3 == 2), len(word))


def interface_turns(rows, ordinary):
    adjoining = internal = 0
    for i in ordinary:
        w = rows[i][0] + "0000"
        zeros = [p for p,bit in enumerate(w) if bit == "0"]
        turn = w.index("00")
        if w[0] == "0":
            assert zeros[1] % 3 == 0
            adjoining += 1
        if turn <= 27:
            q = turn+1
            after = next(p for p in zeros if p>q)
            assert (after-q)%3 == 0
            internal += 1
    assert (adjoining,internal) == (19,13)
    print("Right neighbor survives in all", adjoining, "adjacent and", internal, "nearby internal turns.")


def final_run(zeros):
    lane = zeros[-1] % 3
    start = len(zeros)-1
    while start and zeros[start-1] % 3 == lane:
        start -= 1
    return zeros[start:], (zeros[start] - zeros[start-1] if start else None)


def export_vertices(rows, ordinary):
    candidates = []
    for i in ordinary:
        tape = rows[i][0]+"000"
        turn = tape.index("00")
        group, _ = final_run([p for p,b in enumerate(tape[:turn+1]) if b=="0"])
        if group[0]<3 and all(b-a==3 for a,b in zip(group,group[1:])):
            candidates.append(i)
            assert turn == 2 and group == [2]
    assert candidates == [397,411,496]
    print("A right clip could export a singleton across the cut only in", candidates)
    return candidates


def real_exports(rows, candidates):
    index = {w:i for i,(w,_) in enumerate(rows)}
    tested = Counter()
    deadline = monotonic() + 90

    def observe(k, steps, cells, lo, hi):
        if k<3966 or cells[lo+1]==0:
            return
        assert monotonic() < deadline
        cut = hi-118
        vertex = index["".join(map(str,cells[cut:hi+1]))]
        if vertex not in candidates:
            return
        tested[vertex,"at vertex"] += 1
        q = cells.index(b"\x00\x00",lo,hi+7)
        if q != cut+2:
            tested[vertex,"turned earlier"] += 1
            return
        group, gap = final_run([p for p in range(lo+1,q+1) if cells[p]==0])
        assert any(b-a != 3 for a,b in zip(group,group[1:]))
        assert cells[cut-2:cut] == b"\x01\x01"
        tested[vertex,"reached but nonconsecutive"] += 1
        tested[vertex,"A arrival"] += 1
        if gap == 4:
            tested[vertex,"left wall has length 3 but word fails"] += 1

    for last in checkpoints(8000,observe):
        pass
    print("Blank export candidates through step", last[1], sorted(tested.items()))


def synthetic_export(rows):
    # Mode choice A repeated eight times starts from the late seed and gives
    # this right window. The new left stub is private synthetic input.
    i = 429
    for _ in range(8):
        edge = rows[i][1][0]
        assert edge[0] == "go"
        i = edge[1]
    assert i == 397
    cut = 7
    tape = bytes(map(int, "0111101" + rows[i][0]))
    front = lambda w,left: [p for p in range(left+1,cut+114) if not w[p-left]]
    holes = front(tape,0)
    assert all((b-a)%3 != 2 for a,b in zip(holes,holes[1:]))
    for leg, expected in enumerate((27,3,19,3)):
        trial = transduce(tape)
        out, n, f, _, _ = trial
        assert out is not None and n==expected and not f and raw(tape)==(out,n,f)
        tape = out
        if leg==1:
            assert front(tape,-2)[:4] == [2,5,6,13]
    holes = front(tape,-4)
    assert holes[:2] == [-1,13]
    assert (13+1)%3 == 2
    print("Synthetic export: cut=7, old turn=9, singleton=6, next turn=5, "
          "type-2 pair (-1,13) after exactly 52 raw steps.")


def margin_counterexample(rows, anchor):
    j = anchor
    for state in "ADAA":
        kind, j, _ = rows[j][1][LANE.index(state)]
        assert kind == "go"
    w = bytes(map(int, rows[j][0]))
    stub = bytes([1,1,0,1,1])
    cut = 1+len(stub)
    tape = ZERO+stub+w

    def first_bad(before, limit):
        holes = [p for p, val in enumerate(before[:limit]) if p and val == 0]
        return next(((a,b) for a,b in zip(holes, holes[1:]) if (b-a)%3 == 2), None)

    assert first_bad(tape,cut+13) is None
    out, n, f, _, stop = transduce(tape)
    assert (out, n, f) == raw(tape) and out is not None and not f
    growth = max(0, stop-(cut+118))
    assert growth == 2 and out[1] == 1
    assert first_bad(out, cut+growth+1+13) == (4,21)
    assert first_bad(tape,len(tape)) == (3,23)
    print("Synthetic margin witness: graph vertex", j, "after outer inputs ADAA.")
    print("Stub 11011; old pair (3,23) shrinks to shifted-frame pair (4,21); growth +2.")


def render(folder, anchor, clean, full):
    b = [
        f"def laterIndex : Nat := {anchor}",
        f"def laterOrdinary : List Nat := {clean}",
        f"def laterAll : List Nat := {full}",
    ]
    save(folder / "LateWindowData.lean", lines(["WideData"], b))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--generate", type=Path)
    ns = p.parse_args()
    rows = graph()
    seed = later_seed()
    anchor = next(i for i, (w,_) in enumerate(rows) if w == seed["word"])
    clean, fail_clean = subgroup(rows, anchor, range(3))
    full, fail_full = subgroup(rows, anchor, range(4))
    assert (anchor, len(clean), fail_clean, len(full), fail_full) == (429,82,0,125,39)
    assert min(fixed_orientation_length(rows[i][0]) for i in clean) == 114
    assert min(fixed_orientation_length(rows[i][0]) for i in full) == 17
    assert max(rows[i][0].index("0") for i in clean) == 25
    print("Raw later seed and head/high", anchor, seed)
    print("ABD graph: 82 windows, no fatal edge and no internal type-2 gap in the first 114 cells.")
    print("ABDF graph: 125 windows, 39 fatal edges before offset 13, no internal type-2 gap in the first 17 cells.")
    interface_turns(rows, clean)
    candidates = export_vertices(rows, clean)
    real_exports(rows, candidates)
    synthetic_export(rows)
    margin_counterexample(rows, anchor)
    if ns.generate:
        render(ns.generate, anchor, clean, full)
