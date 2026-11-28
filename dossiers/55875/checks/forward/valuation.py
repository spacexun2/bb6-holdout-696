"""Exact even-return checks for BB6 #55875, with no tape replay."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from hashlib import sha256


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


def v3(n):
    assert n
    exponent = 0
    while n % 3 == 0:
        n //= 3
        exponent += 1
    return exponent


@dataclass(frozen=True)
class Branch:
    A: int
    B: int
    kind: str
    e: int = 0
    shift: int = 0


@cache
def branch(v):
    if v == 1:
        return Branch(3, 0, "one")
    if v == 2:
        return Branch(6, 3, "triple", 1)
    if v % 2:
        return Branch((7 * 2**(v - 1) + 2) // 3, 1, "high-odd")
    e, shift, delta = v - 1, 0, 1
    while True:
        if e == 1:
            return Branch(3 * 2**(v - 1), 3 * shift + 3 * (delta + 1) // 2,
                          "triple", e, shift)
        if e % 2 == 0:
            C = (7 * 2**(e - 1) + 1) // 3
            return Branch(2**(v - e) * C, 2 * C * (shift // 2**e) + delta,
                          "even-division", e, shift)
        h = (e - 1) // 2
        if h % 2 == 0:
            return Branch(3 * 2**(v - 1), 3 * shift + 3 * (h + delta + 1) // 2,
                          "triple", e, shift)
        add = (h + delta + 2) // 2
        if add % 2:
            return Branch(3 * 2**(v - 1), 3 * (shift + add),
                          "triple", e, shift)
        step = add + 2
        shift += step
        new_e = v2(step)
        assert new_e < e
        e, delta = new_e, -3


def literal_first_return(v, u):
    """Evaluate the published recurrence with the full input, independently."""
    x = 2**v * u
    if v == 1:
        return 3 * u
    if v == 2:
        return 6 * u + 3
    if v % 2:
        return ((7 * 2**(v - 1) + 2) // 3) * u + 1
    M, delta = x // 2, 1
    while True:
        e = v2(M)
        t = M // 2**e
        if e == 1:
            return 3 * M + 3 * (delta + 1) // 2
        if e % 2 == 0:
            return (7 * M + 2 * t) // 3 + delta
        h = (e - 1) // 2
        if h % 2 == 0:
            return 3 * M + (3 * h + 3 * delta + 3) // 2
        k = M + (h + delta + 2) // 2
        if k % 2:
            return 3 * k
        M, delta = k + 2, -3


def check_exact(v, u, literal=False):
    x = 2**v * u
    assert u % 2 and (v < 3 or u >= 3) and x >= 10
    br = branch(v)
    A, H = br.A, br.B + 1
    N = A * u + H
    if literal:
        assert N == literal_first_return(v, u) + 1, (v, u, br)
    a = v2(N)
    z = 3**a * (N // 2**a) - 1
    w = v2(z)
    next_u = z // 2**w
    # Exact 2-adic guard for (a, w), then the full odd-part congruence.
    mod2 = 2**(a + w + 1)
    assert (3**a * N - 2**a * (1 + 2**w)) % mod2 == 0
    for m in (3, 5, 13, 27):
        assert (3**a * N - 2**a * (1 + 2**w * (next_u % m))) % (2**(a + w) * m) == 0

    r = v3(x + 1)
    next_r = v3(z + 1)
    b3 = v3(A)
    assert next_r == a + v3(N)
    assert z > x and a + b3 >= 1
    assert (z + 4)**2 <= 3**(a + b3) * (x + 4)**2
    assert next_r > 0 or next_u % 3 == 0

    if br.kind in ("one", "triple"):
        if a:
            assert next_r == a
        else:
            j = br.B // 3
            assert v >= 6 and v3(next_u) == 1 + v3((x + 1) + (2*j - 1))
        if v >= 6 and v % 4 == 2:
            assert br.B == 3 * (v + 2) // 4
            assert a == v2(3*v + 10) - 2
        if v >= 8 and v % 8 == 0:
            assert br.B == 3 * (v + 4) // 4
            assert a == v2(3*v + 16) - 2

    if br.kind == "high-odd":
        C = A // 2
        delta = 2**v - C
        assert a >= 2 and delta == (5 * 2**(v - 2) - 1) // 3
        assert next_r == a + v3(C*(x + 1) + delta)
        assert (v3(C) > 0) == (v % 6 == 1)
        assert (v3(delta) > 0) == (v % 6 == 3)
        if u % 3 == 0 or (r and v % 6 != 3):
            assert next_r == a
        if r and v % 6 == 3 and r != v3(delta):
            assert next_r == a + min(r, v3(delta))

        d = v2(u + 3)
        m = v - 2
        if d != m:
            assert a == 1 + min(d, m)
        else:
            assert a == 1 + m + v2(7*u + (u + 3) // 2**m)
        assert 2**min(a - 1, m) <= u + 3
        S = 3**(a - 1) * (u + 3) - 2**(a - 1)
        assert 2**(a - 1) * z == 7 * 3**(a - 1) * 2**m * u + S
        assert 2**min(a + w - 1, m) <= S
        if S < 2**m:
            assert w == v2(S) - (a - 1)
            assert next_u > 2**(a + 2) * u

    if br.kind == "even-division":
        C = A // 2**(v - br.e)
        delta = C * (2*br.shift - 1) - 2**(br.e + 1)
        assert a >= 2 and next_r == a + v3(C*(x + 1) + delta)

    if v >= 4 and v % 2 == 0:
        assert 8*H <= 9*(v + 12)
        if br.shift:
            first = (v + 12) // 4
            assert br.shift <= first + v2(first) - br.e
        if v >= 6:
            s = v2(A)
            assert a == v2(H) and a < s
            D = 3**a * (H // 2**a) - 1
            assert 0 < D < 2**(s - a)
            assert w == v2(D) and next_u > (2**v * u) // D
    return z, a, w, b3


def solve_input_mod2(v, a, w):
    br = branch(v)
    s = v2(br.A)
    exponent = a + w + 1
    residue = 2**a * pow(3, -a, 2**(w + 1)) * (1 + 2**w) - (br.B + 1)
    assert s < exponent and residue % 2**s == 0
    modulus = 2**(exponent - s)
    return (residue // 2**s) * pow(br.A // 2**s, -1, modulus) % modulus, modulus


def crt(left, left_mod, right, right_mod):
    return left + left_mod * ((right - left) * pow(left_mod, -1, right_mod) % right_mod)


def synthetic():
    count = 0
    for v in range(1, 257):
        for u in range(3, 258, 2):
            if 2**v * u < 10:
                continue
            check_exact(v, u, literal=True)
            count += 1

    ties = []
    for v, r, coefficient, constant, unit_at_tie in ((3, 1, 5, 1, 1), (4, 3, 5, 2, 2), (9, 1, 299, 1, 1)):
        first_depth = r + (v == 9)
        for desired in range(first_depth, first_depth + 12):
            for w in (1, 2, 3, 9, 32, 63):
                a = 2
                left, m2 = solve_input_mod2(v, a, w)
                m3 = 3**(desired + 1)
                unit = unit_at_tie if desired == r else 1
                right = ((unit * 3**desired - constant) * pow(coefficient, -1, m3)) % m3
                u = crt(left, m2, right, m3)
                if u < 3:
                    u += m2 * m3
                z, aa, ww, _ = check_exact(v, u, literal=True)
                assert (aa, ww) == (a, w)
                assert v3(2**v * u + 1) == r and u % 3
                assert v3(z + 1) == a + desired
                if v == 9:
                    assert (2**v * u) % 9 == 5
                count += 1
        ties.append((v, r))
    assert count <= 2_000_000
    print(f"synthetic exact E evaluations: {count}")
    print(f"CRT ties verified for (v, r)={ties}, a=2, 6 w values, 12 carry depths each")
    print("finite high-even constants (v, a, w, B):")
    for v in range(6, 19, 2):
        br = branch(v)
        H = br.B + 1
        a = v2(H)
        D = 3**a * (H // 2**a) - 1
        print(v, a, v2(D), br.B)


def describe(n):
    return str(n) if n.bit_length() <= 192 else f"<{n.bit_length()} bits, low64={n & (2**64-1)}>"


def trajectory(round_limit):
    x, P, res = 10, 0, 0
    digest = sha256()
    maxima = {key: (0, 0) for key in ("v", "a", "r", "eta")}
    first = {}
    phase_counts = {}
    for i in range(round_limit):
        v = v2(x)
        u = x // 2**v
        if v >= 3 and u == 1:
            first["power of two"] = (i, v)
            break
        z, a, w, b3 = check_exact(v, u)
        r, eta = v3(x + 1), v3(u)
        for key, value in (("v", v), ("a", a), ("r", r), ("eta", eta)):
            if value > maxima[key][0]:
                maxima[key] = value, i
        if v >= 3 and v % 2 and eta == 0:
            required = 1 + v3(v)
            if r == required:
                first.setdefault("equal valuation", (i, describe(x), v, u if u < 10**60 else describe(u), r))
                if (x - 2**v) % 3**(required + 1) == 0:
                    first.setdefault("equal valuation and leading unit",
                                     (i, describe(x), v, u if u < 10**60 else describe(u), r))
        if v3(z + 1) < r:
            first.setdefault("r decreases", (i, describe(x), r, describe(z), v3(z + 1)))
        if a == 0:
            first.setdefault("a=0", (i, describe(x), v, describe(z), v3(z // 2**w)))
        br = branch(v)
        phase_counts[br.kind] = phase_counts.get(br.kind, 0) + 1
        P += a + b3
        modulus = 3**P
        res = (3**a * pow(2, -(v + a), modulus) *
               (br.A*(res - 1) + 2**v*(br.B + 1))) % modulus
        assert res == (z + 1) % modulus
        assert (z + 4)**2 <= 14**2 * modulus and 0 < z + 1 < modulus
        digest.update(f"{i}:{x:x}:{v}:{a}:{w}:{b3}:{z:x}\n".encode("ascii"))
        if i < 10:
            print(f"round {i}: x={x}, v={v}, a={a}, w={w}, E(x)={z}, r'={v3(z+1)}, P'={P}")
        x = z
    else:
        i = round_limit
    print(f"trajectory exact E rounds: {i}; last bit length={x.bit_length()}; P={P}")
    print(f"trajectory SHA-256 (round:x_hex:v:a:w:b3:z_hex): {digest.hexdigest()}")
    print(f"branch counts: {phase_counts}")
    print(f"input profile maxima (value, first round): {maxima}")
    for name, witness in first.items():
        print(f"first {name}: {witness}")
    print("all checked 3-adic precisions and shifted square bounds verified")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=2048)
    parser.add_argument("--synthetic-only", action="store_true")
    parser.add_argument("--trajectory-only", action="store_true")
    args = parser.parse_args()
    if not 1 <= args.rounds <= 2048 or (args.synthetic_only and args.trajectory_only):
        parser.error("require 1 to 2048 rounds and at most one mode option")
    if not args.trajectory_only:
        synthetic()
    if not args.synthetic_only:
        trajectory(args.rounds)


if __name__ == "__main__":
    main()

