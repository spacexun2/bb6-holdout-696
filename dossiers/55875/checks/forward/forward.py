"""Exact even returns and profiles from the project forward checker."""

from functools import cache


def v2(value):
    assert value > 0
    return (value & -value).bit_length() - 1


def v3(value):
    assert value > 0
    count = 0
    while value % 3 == 0:
        value //= 3
        count += 1
    return count


@cache
def coefficients(v):
    """F(2^v u)=A*u+B, under the already established safe-even guard."""
    if v == 1:
        return 3, 0
    if v % 2:
        return (7 * (1 << (v - 1)) + 2) // 3, 1
    mu = 1 << (v - 1)
    offset, delta, e = 0, 1, v - 1
    while True:
        if e == 1:
            return 3 * mu, 3 * offset + 3 * (delta + 1) // 2
        if e % 2 == 0:
            scale = (7 * (1 << e) + 2) // 3
            return scale * (mu >> e), scale * (offset >> e) + delta
        h = (e - 1) // 2
        if h % 2 == 0:
            return 3 * mu, 3 * offset + (3 * h + 3 * delta + 3) // 2
        increment = (h + delta + 2) // 2
        if increment % 2:
            return 3 * mu, 3 * (offset + increment)
        offset += increment + 2
        e, delta = v2(offset), -3


def even(x):
    """Return the next even checkpoint and the first odd-run's exact guard."""
    assert x >= 10 and x % 2 == 0
    v = v2(x)
    u = x >> v
    if u == 1:
        return None
    A, B = coefficients(v)
    y1 = A * u + B + 1
    a = v2(y1)
    next_x = pow(3, a) * (y1 >> a) - 1
    assert next_x > x and next_x % 2 == 0
    return next_x, v, a


def profile(x, depth, modulus=1):
    guards = []
    for _ in range(depth):
        e = even(x)
        if e is None:
            return None
        y, v, a = e
        guards.append((v, a, v3(x), v3(x + 1), x % modulus))
        x = y
    return tuple(guards)


def trace(count):
    values = []
    x = 10
    for _ in range(count):
        values.append(x)
        row = even(x)
        if row is None:
            break
        x = row[0]
    return values
