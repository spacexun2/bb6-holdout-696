"""Check the six-pass wall against all prescribed regular source residents."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from time import monotonic


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "696-campaign-2026-11-28T0630"))
from inverse_certificate import inverse_step, metadata
from cohort import enumeration, generate_graph


def check(entries):
    deadline = monotonic() + 75
    candidates = [0, 0, 0]
    live_states = 0
    threats = []
    # Exactly one first shared retreat of two, then six complete passages.
    # The first shared right fold is exterior, as are every allowed left edit
    # in this part of the model. Use a cut at +4 as an overapproximation of
    # the position predicate because no candidate left edit reaches -4.
    entries = entries + [(1031, 4, 2, 32, 2, 0)]
    entries.extend((1031, 4, -4, 31 + i, 0, 0) for i in range(6))
    start = 0x1CB
    for length in range(1, 39):
        word = (1 << length) - 1
        predecessor = -4 - 3 * (length - 1) - 4
        states = {(word, predecessor): {()}}
        for time in range(len(entries)-1, -1, -1):
            earlier = {}
            for state, histories in states.items():
                for before, retreat in inverse_step(entries, time, state):
                    if before[1] > -8 or (time == 0 and (before[0] != start or retreat)):
                        continue
                    extra = ((time, retreat),) if retreat else ()
                    earlier.setdefault(before, set()).update(extra + h for h in histories)
            states = earlier
            live_states += len(states)
            if time == 32 and states:
                for state_histories in states.values():
                    for h in state_histories:
                        if h and h[-1][0]-32 in (0,3,5):
                            candidates[(0,3,5).index(h[-1][0]-32)] += 1
            if not states:
                break
            if live_states > 300_000 or monotonic() > deadline:
                raise TimeoutError("bounded regular-cohort inverse budget")
        if states:
            threats.append((length, sorted((h, sorted(edits)) for (_, h), edits in states.items())))
    return live_states, candidates, threats


def main():
    with redirect_stdout(StringIO()):
        table, _ = enumeration()
        rows = generate_graph()
    live, candidates, threats = check(metadata(rows, table))
    assert live == 704 and candidates == [24, 4, 0]
    assert threats == [(16, [(-8, [((6, 1), (8, 1), (13, 1), (15, 3),
                                   (19, 2), (23, 1), (26, 4), (32, 2))])])]
    print("Regular-cohort inverse states:", live)
    print("Six-pass inverse candidates at ages 0, 3, 5 before imposing birth:", candidates)
    print("Packed spans admitting the regular birth:", threats)


if __name__ == "__main__":
    main()
