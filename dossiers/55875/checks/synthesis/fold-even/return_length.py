"""Exact #55875 first-return length for the even valuation branch."""


def valuation(value):
    """Exponent of 2 dividing a positive integer."""
    assert value > 0
    return (value & -value).bit_length() - 1


def parameters(n):
    if n < 8:
        raise ValueError("requires n + 4 = 2**v * u, v positive even and u odd >= 3")
    v = valuation(n + 4)
    u = (n + 4) >> v
    if v < 2 or v % 2 or u < 3:
        raise ValueError("requires n + 4 = 2**v * u, v positive even and u odd >= 3")
    return v, u


def return_length(n):
    """Return m with P(n) -> P(m). See proof.md for the identities."""
    parameters(n)
    M, delta = (n + 4) // 2, 1
    while True:
        e = valuation(M)
        w = M >> e
        assert e >= 1 and w >= 3
        if e == 1:
            return 3 * M + 3 * (delta + 1) // 2 - 4
        if e % 2 == 0:
            return (7 * M + 2 * w) // 3 + delta - 4
        h = (e - 1) // 2
        if h % 2 == 0:
            return 3 * M + (3 * h + 3 * delta - 5) // 2
        k = M + (h + delta + 2) // 2
        if k % 2:
            return 3 * k - 4
        M, delta = k + 2, -3
