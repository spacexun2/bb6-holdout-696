"""Finite checks of the analytical fuel bound in HEIGHT-LEMMA.md."""
from fractions import Fraction
from itertools import product

from rounds import Machine, anchor, need, next_round, normalized_need


def dyadic(exponent):
    return Fraction(1 << exponent) if exponent >= 0 else Fraction(1, 1 << -exponent)


def path_bound(word, state, start_height=0):
    score = Fraction(0)
    height = start_height
    groups = 0
    i = 0
    while i < len(word):
        token = word[i]
        incr = 1 if token == "L" else -1
        width = 1
        target = state
        cost = Fraction(0)
        if state == "X":
            if token == "O":
                cost = Fraction(2)
            if token == "I":
                target = "E"
        elif token == "L":
            cost = Fraction(1, 4)
        elif token == "O":
            cost = Fraction(1, 2)
        else:
            edge = word[i:i + 2]
            if edge in {"I", "IO"}:
                break
            width = 2
            if edge == "IL":
                incr = 0
                target = "X"
            else:
                assert edge == "II"
                incr = -2
                cost = Fraction(1)
        score += cost * dyadic(-height)
        height += incr
        i += width
        state = target
        groups += 1
    return score, groups


def bounded_check():
    seen = 0
    for size in range(9):
        for tokens in product("LOI", repeat=size):
            tape = "".join(tokens)
            x, e, _ = need(tape)
            assert x - 1 <= path_bound(tape, "X")[0]
            assert Fraction(e, 2) <= path_bound(tape, "E")[0]
            seen += 1
    print("Exhaustive finite fuel upper bounds:", seen, "clean words, both modes")


def blank_check():
    w = anchor(Machine())
    worst = Fraction(0)
    recorded = 0
    misses = []
    for k in range(9, 129):
        m, n = normalized_need(w)
        mark = w[m]
        result, _ = path_bound(w[m + 1:], "X" if mark == "x" else "E", m)
        upper = (result if mark == "x" else 4 * result) + dyadic(-m) * (1 if mark == "x" else 2)
        assert Fraction(n, 1 << m) <= upper
        if upper > 1:
            misses.append((k, upper))
        else:
            recorded += 1
        if k >= 13:
            worst = max(worst, upper)
        w, _ = next_round(w)
    print("Fuel bound certifies", recorded, "of 120 finite rounds; loose exceptions:", misses,
          "worst ratio at k >= 13:", worst)


if __name__ == "__main__":
    bounded_check()
    blank_check()
