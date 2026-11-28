"""Check the odd-v proof schedule for the original #55875 machine."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "wave2" / "55875"))
from batched import Right, transition


MACHINE = "1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
RULES = {q: (row[:3], row[3:]) for q, row in zip("ABCDEF", MACHINE.split("_"))}
J, B = "01", "10"
ZERO = ("0", 1)
RAW_LIMIT = 250_000
RAW_FULL = {(3, 3), (3, 5), (3, 9), (5, 3), (5, 5)}
RAW_RECOVERY = {(7, 3), (9, 5)}


@dataclass(frozen=True)
class Group:
    rule: str
    count: int
    steps: int


@dataclass(frozen=True)
class Boundary:
    name: str
    state: str
    left: tuple
    right: tuple


def h_boundary(name, k, tail):
    return Boundary(name, "A", (), ((J, k - 1), ("1", 1), ("0", 2), *tail))


def a00(count, x=0):
    return Group("A00-y", count, count * (6*x + 10) + 3*count*(count - 1))


def d00(count, x):
    return Group("D0-y", count, count * (6*x + 16) + 9*count*(count - 1))


def expected_m(v, u):
    numerator = 7 * (1 << (v - 1)) + 2
    assert numerator % 3 == 0
    return (numerator // 3) * u - 3


def proof_plan(v, u):
    """Instantiate the proof with integers, without executing the machine."""
    assert v >= 3 and v % 2 == 1 and u >= 3 and u % 2 == 1
    p = (1 << (v - 1)) * u - 2
    yield Group("A0101", p, 4*p)
    yield a00(p)
    yield Group("A00-edge", 1, 2*p + 7)

    tail = ((B, p + 1),)
    yield h_boundary("initial fold", p, tail)
    for j in range(v - 2, -1, -1):
        k = (1 << j) * u - 2
        yield Group("A0101", k, 4*k)
        yield Group("A0110-y", 1, 18)
        if k > 1:
            yield a00(k - 1, x=1)
        yield Group("A00-edge", 1, 2*k + 7)
        tail = ((B, k), ZERO, (B, 2), *tail)
        yield h_boundary(f"fold to segment {j}", k, tail)

    lengths = [(1 << j) * u for j in range(v)]
    lengths[0] -= 2
    lengths[-1] += 1

    def rest(after):
        return tuple(piece for length in lengths[after + 1:] for piece in (ZERO, (B, length)))

    yield h_boundary("merged folded tail", u - 2, ((B, lengths[0]), *rest(0)))
    a = (u - 3) // 2
    if a == 0:
        yield Group("A10", 1, 2)
        yield Group("D0-edge", 1, 7)
        yield Boundary("u=3 edge", "A", (), ((J, 2), (B, 1), *rest(0)))
        yield Group("A0101", 1, 4)
    else:
        yield Group("A0101", a, 4*a)
        yield Group("A10", 1, 2)
        yield d00(1, x=1)
        yield Boundary(
            "first separator", "A", (("y", a - 1), ("x", 4)),
            (ZERO, (B, u - 3), *rest(0)),
        )
        yield Group("A0101", a, 4*a)
        yield a00(a)
        if a > 1:
            yield a00(a - 1, x=a + 4)
        yield Group("A00-edge", 1, 2*u + 7)
        yield h_boundary("first two segments regrouped", u, ((B, 3*u - 3), *rest(1)))
        yield Group("A0101", a + 1, 4*(a + 1))

    yield Group("A10", 1, 2)
    yield d00(1, x=1)
    left = (("y", a), ("x", 4)) if a else (("x", 4),)
    r = 3*u - 4
    for j in range(1, v - 1, 2):
        label = "recovery entry" if j == 1 else f"A segment {j} entry"
        yield Boundary(label, "A", left, (ZERO, (B, r), *rest(j)))
        y = (r + 1) // 2
        s = lengths[j + 1]
        yield Group("A0101", y - 1, 4*(y - 1))
        yield Group("A0100", 1, 4)
        yield Boundary(f"D segment {j + 1} entry", "D", (*left, ("y", y)), ((B, s), *rest(j + 1)))
        yield Group("D10", s, 4*s)
        if j + 1 == v - 1:
            left = (*left, ("y", y), ("x", s))
            yield Boundary("before collapse", "D", left, ())
            break
        yield d00(1, x=s)
        left = (*left, ("y", y - 1), ("x", s + 3))
        r = lengths[j + 2] - 1

    x = 0
    for letter, count in reversed(left):
        if letter == "x":
            x += count
        else:
            yield d00(count, x)
            x += 3*count
    assert x + 1 == expected_m(v, u)
    yield Group("D0-edge", 1, 2*x + 5)
    yield Boundary("first pure return", "A", (), ((J, x + 1),))


def equal_right(actual, expected):
    """Compare compressed half-tapes, including their implicit right zeros."""
    actual, expected = tuple(actual), tuple(expected)
    limit = max(sum(len(p)*n for p, n in runs) for runs in (actual, expected))

    def padded(runs):
        for pattern, count in (*runs, ("0", limit)):
            if count:
                assert len(pattern) in (1, 2)
                yield pattern, len(pattern)*count

    streams = padded(actual), padded(expected)
    blocks = [("", 0), ("", 0)]
    offsets = [0, 0]
    while limit > 0:
        for i, (_, remaining) in enumerate(blocks):
            if remaining == 0:
                blocks[i] = next(streams[i])
                offsets[i] = 0
        (p, p_left), (q, q_left) = blocks
        size = min(p_left, q_left, limit)
        for i in range(min(2, size)):
            if p[(offsets[0] + i) % len(p)] != q[(offsets[1] + i) % len(q)]:
                return False
        blocks = [(p, p_left - size), (q, q_left - size)]
        offsets[0] += size
        offsets[1] += size
        limit -= size
    return True


def tape_for(left, right):
    word = "".join(("10" if letter == "x" else "1110") * count for letter, count in left) + "1"
    tape = {i - len(word) for i, bit in enumerate(word) if bit == "1"}
    tape.update(i for i, bit in enumerate(right.expand()) if bit == "1")
    return tape


def pure_index(tape, head):
    if not tape or min(tape) != head - 1:
        return None
    n = len(tape) - 1
    if max(tape) == head + 2*n - 1 and all((cell - head) % 2 for cell in tape):
        return n
    return None


class RawRun:
    def __init__(self, left, state, right):
        self.tape = tape_for(left, right)
        self.head = 0
        self.state = state

    def advance(self, count, elapsed, last_tick, m, budget):
        assert budget[0] + count <= RAW_LIMIT
        for tick in range(elapsed + 1, elapsed + count + 1):
            rule = RULES[self.state][self.head in self.tape]
            assert rule != "---", (tick, self.state, self.head)
            if rule[0] == "1":
                self.tape.add(self.head)
            else:
                self.tape.discard(self.head)
            self.head += 1 if rule[1] == "R" else -1
            self.state = rule[2]
            budget[0] += 1
            if self.state == "A":
                hit = pure_index(self.tape, self.head)
                assert hit == (m if tick == last_tick else None), (tick, hit, m)

    def check(self, left, state, right):
        assert state == self.state
        assert tape_for(left, right) == {cell - self.head for cell in self.tape}


def check_case(v, u, budget, raw_mode=None, trace=False):
    n = (1 << v) * u - 4
    m = expected_m(v, u)
    plan = tuple(proof_plan(v, u))
    last_tick = sum(event.steps for event in plan if isinstance(event, Group))
    right = Right()
    right.prepend((J, n))
    left = []
    state = "A"
    elapsed = groups = boundaries = 0
    starting_budget = budget[0]
    raw = RawRun(left, state, right) if raw_mode == "full" else None

    for event in plan:
        if isinstance(event, Boundary):
            expected_left = [item for item in event.left if item[1]]
            context = (v, u, elapsed, event.name)
            assert state == event.state and left == expected_left, (context, left, state, event)
            assert equal_right(right.runs, event.right), (context, right.runs, event.right)
            boundaries += 1
            if raw_mode == "recovery" and event.name == "recovery entry":
                raw = RawRun(left, state, right)
            if raw_mode == "recovery" and event.name == "before collapse":
                raw = None
            if trace:
                print(f"  boundary {elapsed}: {event.name} {state} {left} | {event.right}")
            continue

        if elapsed and state == "A" and not left:
            assert right.pure_alternating() is None, (v, u, elapsed)
        if trace:
            print(f"{elapsed:>12} {state} {left} | {list(right.runs)} -> {event.rule} x{event.count}")
        state, steps, count, rule = transition(left, state, right)
        assert (rule, count, steps) == (event.rule, event.count, event.steps), (v, u, elapsed, event, rule, count, steps)
        if raw is not None:
            raw.advance(steps, elapsed, last_tick, m, budget)
            raw.check(left, state, right)
        elapsed += steps
        groups += 1

    assert elapsed == last_tick and state == "A" and not left and right.pure_alternating() == m
    return n, m, elapsed, groups, boundaries, budget[0] - starting_budget


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trace", nargs=2, type=int, metavar=("V", "U"))
    args = parser.parse_args()
    budget = [0]
    if args.trace is not None:
        v, u = args.trace
        if v < 3 or v % 2 == 0 or u < 3 or u % 2 == 0:
            parser.error("V and U must be odd integers >= 3")
        n, m, steps, groups, boundaries, _ = check_case(v, u, budget, trace=True)
        print(f"P({n}) -> P({m}): {steps} steps, {groups} groups, {boundaries} checkpoints")
        return

    cases = [(v, u) for v in range(3, 12, 2) for u in (*range(3, 32, 2), 39, 63, 127, 511, 2047, 8191, 67207)]
    cases.extend((v, u) for v in (13, 31, 65) for u in (3, 5, 67207))
    total_groups = total_boundaries = 0
    for v, u in cases:
        raw_mode = None
        if (v, u) in RAW_FULL:
            raw_mode = "full"
        elif (v, u) in RAW_RECOVERY:
            raw_mode = "recovery"
        n, m, steps, groups, boundaries, raw_steps = check_case(v, u, budget, raw_mode)
        total_groups += groups
        total_boundaries += boundaries
        if raw_mode:
            print(f"raw {raw_mode:8} v={v:2} u={u:2} n={n:4} m={m:4} "
                  f"raw_steps={raw_steps} whole_return_steps={steps}")
    print(f"pass: {len(cases)} grouped cases, {total_groups} groups, {total_boundaries} exact tape checkpoints")
    print(f"raw instructions: {budget[0]} / {RAW_LIMIT}, original {MACHINE}")


if __name__ == "__main__":
    main()
