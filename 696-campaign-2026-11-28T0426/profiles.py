"""Test consistency and contraction of finite all-timings active entry profiles."""

from collections import deque
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from time import monotonic


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0231"
sys.path.insert(0, str(PREVIOUS))
from replacement_probe import generate_graph, seed, visit


WIDTHS = (192,384,768,1536,3072)


def active_period(width, initial, table, deadline):
    keep = (1 << width)-1
    inside = (1 << (width-3))-1
    frontier = {initial & keep}
    phase = 5
    past = {}
    trajectory = []
    work = 0
    while monotonic() < deadline and work < 1_200_000:
        key = phase, frozenset(frontier)
        if key in past:
            assert len(trajectory)-past[key] == 14
            return past[key], trajectory, work
        past[key] = len(trajectory)
        pending = deque(frontier)
        local = set(frontier)
        outputs, entries = set(), set()
        next_phase = None
        while pending:
            word = pending.popleft()
            work += 1
            for (phase_after,target),(kind,_) in visit(phase,word,width,table,keep):
                if kind == "active":
                    assert next_phase is None or next_phase == phase_after
                    next_phase = phase_after
                    outputs.add(target)
                    entries.add(word & inside)
                elif target not in local:
                    pending.append(target)
                    local.add(target)
        assert len(entries) == 1 and next_phase is not None
        trajectory.append((phase,entries.pop()))
        phase,frontier = next_phase,outputs
    raise TimeoutError(("active-entry profile",width,work))


def prefix_agreement(left, right, width):
    delta = left ^ right
    return width if delta == 0 else (delta & -delta).bit_length()-1


def compare_one_period(rows, width, deadline):
    """Conservative check over all histories represented at the sampled active indices."""
    by_phase = {}
    for (phase,before), (following,after) in zip(rows,rows[14:]+rows[-14:]):
        assert phase == following
        by_phase.setdefault(phase,set()).add((before,after))
    worst_deficit = None
    qualified = 0
    for phase, choices in by_phase.items():
        choices = sorted(choices)
        outcomes = {}
        for before,after in choices:
            if monotonic() > deadline:
                raise TimeoutError(("contraction",width))
            # A repeated whole projected prefix with a different successor
            # already refutes a single-valued recurrence on this abstraction.
            if before in outcomes and outcomes[before] != after:
                a = prefix_agreement(outcomes[before],after,width)
                candidate = a-width,phase,width,a
                worst_deficit = candidate if worst_deficit is None else min(worst_deficit,candidate)
            outcomes[before] = after
        for index,(left,next_left) in enumerate(choices):
            if index%128 == 0 and monotonic() > deadline:
                raise TimeoutError(("contraction",width))
            for right,next_right in choices[index+1:]:
                known = prefix_agreement(left,right,width)
                future = prefix_agreement(next_left,next_right,width)
                if known < 9:  # Compare above the original nine-bit guard.
                    continue
                qualified += 1
                candidate = future-min(width,known+3),phase,known,future
                worst_deficit = candidate if worst_deficit is None else min(worst_deficit,candidate)
    return qualified,worst_deficit


def main():
    deadline = monotonic()+105
    with redirect_stdout(StringIO()):
        table = generate_graph()
    initial = seed(table,max(WIDTHS))
    settled = {}
    for width in WIDTHS:
        first, rows, work = active_period(width,initial,table,deadline)
        profile = dict(rows[first:])
        assert len(profile) == 14
        assert all({phase:word & ((1 << (n-3))-1) for phase,word in profile.items()} == old
                   for n,old in settled.items())
        settled[width] = profile
        print(f"{width} cells: exact inner {width-3} entries agree across all timings and smaller widths. "
              f"Sets repeat at {first} plus 14 active indices after {work:,} local states.",flush=True)
        mask = profile[5]
        strata = []
        for j in range(1,9):
            k = 1 << j
            samples = {tuple((mask >> (k*t+r)) & 1 for t in range((width-3)//k))
                       for r in range(k)}
            strata.append(len(samples))
        print("  Phase 5 sampled subsequence counts at powers two:",strata,flush=True)
        comparisons,worst = compare_one_period(rows,width-3,deadline)
        print(f"  {comparisons:,} pair comparisons, least relative to +3 clipped at width "
              f"(margin, phase, before, after): {worst}",
              flush=True)


if __name__ == "__main__":
    main()
