"""Bounded checks of the height estimates and exact-front obstruction."""
from itertools import product

from rounds import (
    Machine, anchor, height, need, next_round, normalized_need, visit_batch,
)


def forward_core(word):
    return word[len(word) - len(word.lstrip("L")):]


def phase(word):
    m = len(word) - len(word.lstrip("L"))
    core = forward_core(word)
    if core.startswith("xO" + "L" * (m - 1) + "I"):
        return "x", m
    if (core + "O").startswith("z" + "L" * (m - 1) + "O"):
        return "z", m
    raise AssertionError(word)


def lower_bound(word, later):
    old, new = height(word), height(later)
    m = len(word) - len(word.lstrip("L"))
    ell = len(later) - len(later.lstrip("L"))
    initial, final = word[m], later[ell]
    assert ell >= m
    for p, (before, after) in enumerate(zip(old, new)):
        offset = 0 if initial == "x" or p <= m + 1 else -2
        if final == "z" and p >= ell + 1:
            offset += 2
        assert after >= before + offset, (word, later, p, before, after, offset)
    return min(len(old), len(new))


def front_check():
    raw = Machine()
    word = anchor(raw)
    word, _ = next_round(word)
    history = []
    cuts = 0
    for k in range(10, 129):
        mark, m = phase(word)
        assert m >= 2
        later, death = next_round(word)
        next_marker, next_m = phase(later)
        assert (next_marker, next_m) == (("z", m + 1) if mark == "x" else ("x", m))
        cuts += lower_bound(word, later)
        history.append(word)
        word = later
    joint = 0
    for first, second, third in zip(history, history[1:], history[2:]):
        for h0, _, h2 in zip(height(first), height(second), height(third)):
            assert h2 >= h0
            joint += 1
    print("Round fronts for 10..128: one-step cuts", cuts, "two-step cuts", joint)


def bounded_stencils():
    branches = 0
    cuts = 0
    for size in range(8):
        for t in product("LOI", repeat=size):
            tail = "".join(t).rstrip("O")
            for lead in range(2, 10):
                for mark in "xz":
                    word = "L" * lead + mark + tail
                    out = next_round(word)
                    if out is None:
                        continue
                    cuts += lower_bound(word, out[0])
                    branches += 1
    print("Synthetic clean rounds", branches, "cuts satisfying signed bound", cuts)


def near_floor():
    for m in range(2, 65):
        # A prescribed periodic tail can start immediately after this I O.
        for cycles in (0, 3, 11):
            for r in (2 * m - 3, 2 * m - 2):
                suffix = "O" * r + "IO" + "IOOO" * cycles + "I"
                word = "L" * m + "xO" + "L" * (m - 1) + "I" + suffix
                want = 1 + (1 << (r - m + 2))
                assert need(suffix)[1] == (1 << r) - 1
                assert normalized_need(word) == (m, want)
                completed = next_round(word)
                assert (completed is not None) == (r == 2*m - 3), (m, cycles, r)
    tiny = "LLxOLIOOIOI"
    assert normalized_need(tiny) == (2, 5)
    assert next_round(tiny) is None
    print("Exact-front family with two adjacent thresholds: checked m=2..64, three periodic tail lengths")
    print("Constructed threshold tape", tiny, "one visit", visit_batch(tiny, 1))


if __name__ == "__main__":
    front_check()
    bounded_stencils()
    near_floor()
