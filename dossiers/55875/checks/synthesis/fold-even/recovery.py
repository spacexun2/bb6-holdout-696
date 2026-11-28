"""Compute and cross-check exact #55875 even-valuation recovery boundaries."""

import argparse
from collections import deque
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys

from return_length import parameters, return_length


@dataclass(frozen=True)
class Boundary:
    ticks: int
    phase: str
    k: int
    runs: tuple  # Empty for P(k), otherwise H(k, (10)^runs[0] 0 ...).


def push(left, block, count):
    if count:
        if left and left[-1][0] == block:
            count += left.pop()[1]
        left.append((block, count))


def clear_left(left, state):
    """A00- or D0-clear all Y, then reflect at the empty left boundary."""
    x = cost = 0
    for block, count in reversed(left):
        if block == "X":
            x += count
        elif state == "A":
            cost += count * (6 * x + 10) + 3 * count * (count - 1)
            x += count
        else:
            cost += count * (6 * x + 16) + 9 * count * (count - 1)
            x += 3 * count
    return x, cost + 2 * x + (7 if state == "A" else 5)


def fold_all(k, run):
    runs = deque([run])
    cost = 0
    while k % 2 == 0:
        assert k >= 4
        k = k // 2 - 1
        runs[0] += 2
        runs.appendleft(k)
        cost += 3 * k * k + 13 * k + 15
    return k, list(runs), cost


def odd_marker(k):
    """Open H(k, (10)^a 0 T), k odd >= 3, a >= 1."""
    assert k >= 3 and k % 2
    r = (k - 1) // 2
    left = []
    push(left, "Y", r - 1)
    push(left, "X", 4)
    return left, 4 * r + 24


def prepare(k, runs):
    """H(k, (10)^k 0 T) -> H(k+2, (10)^(k-1) T)."""
    assert k % 2 and runs[0] == k
    remaining = runs[1:]
    remaining[0] += k - 1
    if k == 1:
        return 3, remaining, 9
    left, cost = odd_marker(k)
    push(left, "Y", (k - 1) // 2)
    x, close_cost = clear_left(left, "A")
    assert x == k + 2
    return x, remaining, cost + 2 * (k - 1) + close_cost


def reassemble(k, runs):
    """Consume a separated tail. Return either H(k, (10)^l) or P(k)."""
    assert len(runs) >= 2 and runs[0] == 3 * k - 3
    left, cost = odd_marker(k)
    push(left, "Y", runs[0] // 2)
    cost += 2 * runs[0]

    for i in range(1, len(runs) - 1, 2):
        b, c = runs[i : i + 2]
        block, count = left.pop()
        assert block == "Y"
        push(left, "Y", count - 1)
        push(left, "X", b + 3)
        push(left, "Y", c // 2)
        cost += 10 * b + 16 + 4 * (c // 2)
        if c % 2:
            assert i + 2 == len(runs)
            x, close_cost = clear_left(left, "A")
            y = sum(count for block, count in left if block == "Y")
            return x, (y + 1,), cost + close_cost

    assert len(runs) % 2 == 0
    b = runs[-1]
    push(left, "X", b)
    x, close_cost = clear_left(left, "D")
    return x + 1, (), cost + 4 * b + close_cost


def finish_single(k, run):
    """Close H(k, (10)^run), k odd, or return a new H boundary."""
    left, cost = odd_marker(k)
    push(left, "Y", run // 2)
    cost += 4 * (run // 2)
    if run % 2 == 0:
        x, close_cost = clear_left(left, "D")
        return x + 1, (), cost + close_cost
    x, close_cost = clear_left(left, "A")
    return x, (x - 3,), cost + close_cost


def boundaries(n):
    """Return the exact elapsed raw instruction counts and normalized tapes."""
    parameters(n)
    k = n // 2
    runs = (k + 1,)
    ticks = 3 * k * k + 13 * k + 7
    result = [Boundary(0, "input", n, ()), Boundary(ticks, "initial sweep", k, runs)]

    while runs:
        if k % 2 == 0:
            k, folded, cost = fold_all(k, runs[0])
            ticks += cost
            result.append(Boundary(ticks, "after halving", k, tuple(folded)))
            k, prepared, cost = prepare(k, folded)
            ticks += cost
            runs = tuple(prepared)
            result.append(Boundary(ticks, "after first recovery", k, runs))
            if len(runs) > 1:
                k, runs, cost = reassemble(k, runs)
                ticks += cost
                phase = "after separated sweep" if runs else "first return"
                result.append(Boundary(ticks, phase, k, runs))
        else:
            k, runs, cost = finish_single(k, runs[0])
            ticks += cost
            phase = "after single-run reflection" if runs else "first return"
            result.append(Boundary(ticks, phase, k, runs))
    assert k == return_length(n)
    return result


def right_pieces(boundary):
    if not boundary.runs:
        yield "01", boundary.k
        return
    yield "01", boundary.k - 1
    yield "1", 1
    yield "0", 2
    for i, count in enumerate(boundary.runs):
        if i:
            yield "0", 1
        yield "10", count


def format_boundary(boundary):
    if not boundary.runs:
        body = f"P({boundary.k})"
    else:
        runs = ", ".join(str(count) for count in boundary.runs)
        body = f"H({boundary.k}, Z runs [{runs}])"
    return f"{boundary.ticks:>16}  {boundary.phase:28}  {body}"


def same_right(actual_right, boundary, right_type):
    right = right_type()
    right.runs = actual_right.runs.copy()
    for pattern, count in right_pieces(boundary):
        width = len(pattern) * count
        matched = right.match_length(pattern)
        if matched is not None and matched < width:
            return False
        right.drop(width)
    return right.match_length("0") is None


def check_batched(expected, right_type, transition):
    right = right_type()
    right.prepend(("01", expected[0].k))
    state = "A"
    left = []
    i = ticks = 0
    while True:
        checkpoint = expected[i]
        assert ticks <= checkpoint.ticks, checkpoint
        if ticks == checkpoint.ticks:
            assert state == "A" and not left and same_right(right, checkpoint, right_type), (
                expected[0], checkpoint, state, left, list(right.runs)
            )
            i += 1
            if i == len(expected):
                return
        if ticks and state == "A" and not left:
            assert right.pure_alternating() is None, (expected[0], ticks)
        state, cost, _, _ = transition(left, state, right)
        ticks += cost


def raw_step(tape, head, state, rules):
    token = rules[state][int(head in tape)]
    assert token != "---", (state, head)
    if token[0] == "1":
        tape.add(head)
    else:
        tape.discard(head)
    head += 1 if token[1] == "R" else -1
    return head, token[2]


def check_raw(expected, rules):
    """Run one original instruction at a time and reject any earlier P."""
    n = expected[0].k
    final = expected[-1]
    tape = {-1, *range(1, 2 * n, 2)}
    state, head = "A", 0
    for ticks in range(1, final.ticks + 1):
        head, state = raw_step(tape, head, state, rules)
        if state != "A" or head in tape or head - 1 not in tape or min(tape) != head - 1:
            continue
        k = len(tape) - 1
        if max(tape) == head + 2 * k - 1 and all(
            i in tape for i in range(head + 1, head + 2 * k, 2)
        ):
            assert (k, ticks) == (final.k, final.ticks), (n, k, ticks, final)
            return
    raise AssertionError((n, "no raw P at predicted boundary", final))


def h_prefix(k):
    return "01" * (k - 1) + "100"


def protected_fixtures():
    """Raw fixtures for fold, preparation, and crossing one separator pair."""
    for k in (4, 6, 10):
        q = k // 2 - 1
        right = h_prefix(q) + "10" * q + "0" + "10" * 2
        cost = 3 * q * q + 13 * q + 15
        yield "", "A", h_prefix(k), "", "A", right, cost
    for k in (1, 3, 5):
        _, _, cost = prepare(k, [k, 1])
        right = h_prefix(k + 2) + "10" * (k - 1)
        yield "", "A", h_prefix(k) + "10" * k + "0", "", "A", right, cost
    for b, c in ((1, 1), (2, 2), (3, 5), (4, 6)):
        left = "xyxx"
        right = "10" * b + "0" + "10" * c + "0"
        cost = 10 * b + 16 + 4 * (c // 2)
        yield (
            left + "y", "D", right,
            left + "x" * (b + 3) + "y" * (c // 2),
            "A" if c % 2 else "D", "00" if c % 2 else "", cost,
        )


def check_raw_protected(fixtures, rules, local_position):
    for left, state, right, left2, state2, right2, cost in fixtures:
        for bits in product("01", repeat=5):
            tail = "".join(bits)
            tape = local_position(left, right + tail)
            head, current = 0, state
            for _ in range(cost):
                assert head < len(right), (left, state, right, tail, head)
                head, current = raw_step(tape, head, current, rules)
            assert current == state2 and local_position(left2, right2 + tail) == {
                i - head for i in tape
            }, (left, state, right, tail)


def verify(raw):
    source = Path(__file__).resolve().parents[2] / "wave2" / "55875"
    sys.path.insert(0, str(source))
    from batched import Right, transition
    from macro import decode_machine, local_position
    from trace import ORIGINAL

    cases = [(v, u) for v in range(2, 128, 2) for u in (3, 5, 7, 101)]
    for v, u in cases:
        check_batched(boundaries((1 << v) * u - 4), Right, transition)
    print(f"Compressed cross-check: all exact phase boundaries on {len(cases)} inputs.")

    v = 8180
    n = (1 << v) * 3 - 4
    assert boundaries(n)[-1].k == return_length(n)
    print(f"Arithmetic and phase calculations agree at v={v}, u=3.")

    if raw:
        raw_cases = [boundaries((1 << v) * u - 4) for v, u in (
            (2, 3), (4, 3), (4, 5), (4, 7), (6, 3)
        )]
        rules = decode_machine(ORIGINAL)
        fixtures = list(protected_fixtures())
        tail_cost = 32 * sum(fixture[-1] for fixture in fixtures)
        total = tail_cost + sum(case[-1].ticks for case in raw_cases)
        assert total <= 250_000
        check_raw_protected(fixtures, rules, local_position)
        print(f"Raw protected tails: {32 * len(fixtures)} fixtures, {tail_cost} instructions.")
        for case in raw_cases:
            check_raw(case, rules)
            print(f"Raw first return: P({case[0].k}) -> P({case[-1].k}) in {case[-1].ticks} instructions.")
        print(f"Total raw instructions executed: {total}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--verify", action="store_true")
    modes.add_argument("--raw", action="store_true", help="include bounded raw instruction checks")
    args = parser.parse_args()
    if args.verify or args.raw:
        if args.n is not None:
            parser.error("pass either n or a verification flag")
        verify(args.raw)
    elif args.n is None:
        parser.error("pass n or a verification flag")
    else:
        for checkpoint in boundaries(args.n):
            print(format_boundary(checkpoint))
