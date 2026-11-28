"""Verify a forward safety window after a high even input valuation."""

from functools import cache
from math import isqrt

from forward import coefficients, even, trace, v2, v3


def scalar(x, *, extended=False):
    """Evaluate one F return directly, from the internal restart recurrence."""
    if x & 1:
        return (3*x+1)//2
    v = v2(x)
    u = x >> v
    if v >= 3 and u == 1 and not extended:
        return None
    if v == 1:
        return 3*u
    if v == 2:
        return 6*u+3
    if v & 1:
        return ((7*(1 << (v-1))+2)//3)*u+1
    M, delta = x//2, 1
    while True:
        e = v2(M)
        w = M >> e
        if e == 1:
            return 3*M + 3*(delta+1)//2
        if not e & 1:
            return (7*M+2*w)//3+delta
        h = (e-1)//2
        if not h & 1:
            return 3*M+(3*h+3*delta+3)//2
        k = M+(h+delta+2)//2
        if k & 1:
            return 3*k
        M, delta = k+2, -3


@cache
def affine(c):
    if c & 1:
        return 3, 1, (3*c+1)//2
    v = v2(c)
    A, B = coefficients(v)
    return A, v, A*(c >> v)+B


def certified_window(v, visits, odds=(3, 5, 31)):
    initial_coeff, shadow = coefficients(v)
    assert v >= 6 and not v & 1
    w0 = v2(initial_coeff)
    L = (14*v).bit_length()
    assert (visits+1)*L + 3*visits*(visits+1)//2 <= w0
    C = initial_coeff
    actual = [scalar((1 << v)*u) for u in odds]
    multiplier_valuation_3 = v3(C)
    odd_steps = 0
    for j in range(visits+1):
        w = v2(C)
        assert -j*L - 3*j*(j-1)//2 + w0 <= w
        assert 0 < shadow < 1 << (L+3*j) <= 1 << w
        precision3 = 3**multiplier_valuation_3
        for u, x in zip(odds, actual):
            assert x == C*u+shadow
            assert x % precision3 == shadow % precision3
            assert v2(x) == v2(shadow) < w
            assert x > 1 << w  # Safe here even if the small D is a power.
            if v3(shadow+1) < multiplier_valuation_3:
                assert v3(x+1) == v3(shadow+1)
        assert multiplier_valuation_3 >= odd_steps
        if j == visits:
            break
        slope, denominator_v, new_shadow = affine(shadow)
        assert new_shadow == scalar(shadow, extended=True)
        assert 0 < new_shadow <= 8*shadow
        assert denominator_v < w
        odd_steps += shadow & 1
        multiplier_valuation_3 += v3(slope)
        C = (C*slope) >> denominator_v
        shadow = new_shadow
        actual = [scalar(x) for x in actual]
    return {"v": v, "verified_returns_after_first": visits, "end_w2": v2(C),
            "end_w3": multiplier_valuation_3, "odd_returns": odd_steps,
            "shadow_bits": shadow.bit_length()}


def finite_blocks(u):
    predicted = {
        6: ((96*u+6, 0), (216*u+14, 1), (486*u+32, 1)),
        8: ((576*u+14, 1), (1296*u+32, 1), (3645*u+107, 2)),
        10: ((2304*u+14, 1), (5184*u+32, 1), (13851*u+89, 2)),
    }
    for v, word in predicted.items():
        x = (1 << v)*u
        for y, a in word:
            row = even(x)
            assert row == (y, v2(x), a)
            x = y
        assert (x+1) % 3 == 0


def first_split(v, cap=1024):
    """Map an entire odd-quotient family until its next entry valuation splits."""
    C, D = coefficients(v)
    odd_domain = True
    actual = [scalar((1 << v)*u) for u in (3, 5, 31)]
    for j in range(cap):
        params = (3, 5, 31) if odd_domain else (1, 2, 15)
        assert actual == [C*p+D for p in params]
        w = v2(C)
        d = v2(D)
        if w == d or (not odd_domain and w < d):
            c, b = C >> w, D >> w
            assert c & 1
            for extra in (1, 2, 5, 11, 20):
                m = 1 << (extra + 1)
                u = ((1 << extra) - b) * pow(c, -1, m) % m + m
                assert u >= 3 and (not odd_domain or u & 1)
                assert v2(C*u+D) == w + extra
            return j, C, D, w, odd_domain
        if w == 0:
            # Here u ranges over odd integers and C is odd while D is even.
            # Rebase u=2s+1 before applying the odd affine step.
            assert odd_domain and d > 0
            C, D = 2*C, C+D
            odd_domain = False
            w, d = v2(C), v2(D)
        v_next = min(w, d)
        if v_next == 0:
            assert C % 2 == 0 and D % 2 == 1
            C, D = 3*C//2, (3*D+1)//2
        else:
            A, B = coefficients(v_next)
            C, D = A*(C >> v_next), A*(D >> v_next)+B
        actual = [scalar(x) for x in actual]
    return None


def main():
    for v in (4096, 4098, 4352, 4604, 6178, 8192, 16384, 32768, 65536):
        print(certified_window(v, isqrt(v)//2))
    for u in range(3, 1000, 2):
        finite_blocks(u)
    print("Finite tests of the closed v=6,8,10 formulas on 499 odd quotients each.")
    residues = {(pow(2, t, 3645), t) for t in range(972)}
    assert {t for r, t in residues if r == 107} == {117}
    assert pow(2, 972, 3645) == 1
    for t in (117, 117+972, 117+2*972):
        u, rem = divmod((1 << t)-107, 3645)
        assert rem == 0 and u >= 3 and u & 1
        x = 256*u
        for expected in ((8, 1), (1, 1), (4, 2)):
            x, v, a = even(x)
            assert (v, a) == expected
        assert x == 1 << t and even(x) is None
    assert {pow(2, t, 19) for t in (3, 9, 15)} == {8, 18, 12}
    print("v=8 synthetic near-endpoint family: t=117 mod 972, all t>=117; three replays.")
    for v in (6, 8, 10, 12, 16, 18):
        print("first valuation split", v, first_split(v))
    xs = trace(2048)
    high = {}
    for i, x in enumerate(xs):
        v = v2(x)
        if v in (6, 8, 10):
            finite_blocks(x >> v)
            high[v] = high.get(v, 0) + 1
            if high[v] == 1:
                print("First occurrence on the x0=10 orbit for v", v, "at E index", i)
    print("Orbit counts through 2048 entries:", high)


if __name__ == "__main__":
    main()
