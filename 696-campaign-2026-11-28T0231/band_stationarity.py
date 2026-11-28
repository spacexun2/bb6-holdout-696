"""Check active-indexed sets of exact exterior masks, including all shallow timings."""

from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from time import monotonic

from replacement_probe import first_bad, generate_graph, seed, visit


WIDTHS = (9,24,64,96,192,384,768,1536)
PER_WIDTH_STATE_CAP = 300_000


def all_timings(n, initial, rows, deadline):
    first = tuple(w.index("0") for w,_,_ in rows)
    keep = (1 << n)-1
    phase, prior = 5, {initial & keep}
    seen = {}
    max_variation = 0
    max_choices = 0
    visits = 0
    for age in range(7*n+400):
        key = phase, frozenset(prior)
        if key in seen:
            assert age-seen[key] == 14
            print(f"{n:4} cells: repeats active indices {seen[key]},{age}; "
                  f"max {max_choices} entry masks and {max_variation} outer varying bits; "
                  f"{visits:,} local state checks.",flush=True)
            return
        seen[key] = age
        waiting = deque(prior)
        local = set(prior)
        entries = set()
        outputs = set()
        while waiting:
            value = waiting.popleft()
            assert first_bad(value,first[phase]) is None
            visits += 1
            if visits % 256 == 0:
                assert monotonic()<deadline and visits<PER_WIDTH_STATE_CAP
            for (new_phase,target),(event,_) in visit(phase,value,n,rows,keep):
                if event == "active":
                    entries.add(value)
                    outputs.add(target)
                    successor = new_phase
                elif target not in local:
                    local.add(target)
                    waiting.append(target)
        assert entries and outputs
        reference = next(iter(entries))
        different = 0
        for value in entries:
            different |= reference ^ value
        if different:
            distance = (different & -different).bit_length()-1
            max_variation = max(max_variation,n-distance)
        max_choices = max(max_choices,len(entries))
        phase, prior = successor, outputs
    raise AssertionError("No active-index repeat within the finite budget")


def canonical_cycle(initial, n, rows, require_orientation=False):
    keep = (1 << n)-1
    phase,value = 5,initial
    while True:
        if require_orientation:
            assert first_bad(value,rows[phase][0].index("0")) is None
        target, (event, _) = next((target,label) for target,label in visit(phase,value,n,rows,keep)
                                   if label[0] != "fringe")
        phase,value = target
        if event == "active" and phase == 5:
            if require_orientation:
                assert first_bad(value,rows[phase][0].index("0")) is None
            return value


def prefix_contraction_probe(initial, rows, deadline):
    n = 192
    keep = (1 << n)-1
    first = 5,initial & keep
    seen = {first}
    todo = [first]
    entries = {first[1]}
    for s in todo:
        assert monotonic()<deadline and len(seen)<4096
        for target, (event, _) in visit(*s,n,rows,keep):
            if target not in seen:
                seen.add(target)
                todo.append(target)
            if target[0] == 5 and event == "active":
                entries.add(target[1])
    pairs = [(v,canonical_cycle(v,n,rows)) for v in sorted(entries)]
    least = n
    for j,(v,w) in enumerate(pairs):
        for x,y in pairs[j+1:]:
            if not (w^y):
                continue
            old = ((v^x)&-(v^x)).bit_length()-1
            new = ((w^y)&-(w^y)).bit_length()-1
            least = min(least,new-old)
    assert least == 3
    print(f"On {len(pairs)} seed-reachable phase-5 entries at width 192, the least canonical-cycle drift is {least} cells left.")
    left,right = 0x188802,0x388802
    assert left % 512 == right % 512 == initial % 512
    got_left = canonical_cycle(left,22,rows,require_orientation=True)
    got_right = canonical_cycle(right,22,rows,require_orientation=True)
    assert (got_left,got_right) == (0x120090,0x20090)
    print("A private pair with the same inner nine bits stays oriented, yet its difference moves from offset 21 to 20 in one canonical cycle.")


def main():
    deadline = monotonic()+85
    with redirect_stdout(StringIO()):
        rows = generate_graph()
    initial = seed(rows,max(WIDTHS))
    for n in WIDTHS:
        all_timings(n,initial,rows,deadline)
    prefix_contraction_probe(initial,rows,deadline)


if __name__ == "__main__":
    main()
