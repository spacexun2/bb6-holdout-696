"""Budgeted two-cohort tail test for the sole six-pass history."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from time import monotonic


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "696-campaign-2026-11-28T0630"))
from inverse_certificate import metadata, pulse
from cohort import enumeration, generate_graph, trailing, visible_mask


# At most 73 effective actions can move the leading hole left by three.
# Use a single bit for all endpoints at or left of this far representative.
FAR = -260
MAX_WORDS = 350_000
MAX_SECONDS = 90


def wait_once(word, endpoint, predecessors):
    degree = word.bit_length()-1
    adjacent = endpoint-3*degree-1
    assert adjacent>FAR and (adjacent-FAR)%3==0
    index = (adjacent-FAR)//3
    near = 1 << index
    assert predecessors < 2*near
    if predecessors & (near-1):
        yield word, predecessors & (near-1)
    if predecessors & near and degree:
        # The adjacent predecessor must retreat at least once. All smaller
        # endpoints are admitted and represented by an interval of set bits.
        yield word ^ (1 << degree), near-1


def guard(states, deadline, label):
    if len(states) > MAX_WORDS or monotonic() > deadline:
        raise TimeoutError(f"{label} exceeded the bounded state or time budget")


def run(entries, deadline):
    # Assume the prior two-lane retreat has already propagated one generation.
    states = {0x1cb: 1 << ((-8-FAR)//3)}
    demanded = {6: 1, 8: 1, 13: 1, 15: 3, 19: 2, 23: 1, 26: 4, 32: 2}
    schedule = [(r, (row, cut, visible)) for row, cut, _, _, r, visible in entries]
    schedule.append((2, None))
    for age in range(33):
        if age in demanded:
            schedule.append((demanded[age], None))
        if age < 32:
            schedule.append((0, None))
    endpoint = 35
    for age, (retreat, observed) in enumerate(schedule):
        result = {}
        for word, predecessors in states.items():
            for w, eligible in wait_once(word, endpoint, predecessors):
                if observed:
                    row, cut, visible = observed
                    if visible_mask(w, endpoint, cut) != visible:
                        continue
                    if row == 1025 and visible_mask(w, endpoint, cut - 3) != visible:
                        continue
                if retreat and trailing(w) != retreat:
                    continue
                out = pulse(w, retreat)
                result[out] = result.get(out,0) | eligible
            if len(result) > MAX_WORDS:
                break
        guard(result, deadline, f"effective action {age} (right retreat {retreat})")
        states = result
        endpoint -= 3 * retreat
        if not states or age in (21, 25, 30, 31) or age>31 and retreat:
            pairs = sum(mask.bit_count() for mask in states.values())
            print(f"Action {age}: {len(states):,} words, {pairs:,} word/endpoint pairs.", flush=True)
        if not states:
            return
    print("The single-word model for the older predecessor still admits the history.")


def main():
    deadline = monotonic() + MAX_SECONDS
    with redirect_stdout(StringIO()):
        table, _ = enumeration()
        rows = generate_graph()
    entries = metadata(rows, table)
    try:
        run(entries,deadline)
    except TimeoutError as error:
        print(f"Stopped at the declared budget. {error}")


if __name__ == "__main__":
    main()
