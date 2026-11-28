"""Independent token-batch and raw-machine checks for BB6 holdout 36869.

The visit identities are mathematical inputs stated in HEIGHT-LEMMA.md. All arithmetic
and tape handling here are independent implementations.
"""
from dataclasses import dataclass
from itertools import accumulate, product
import argparse
import sys

sys.setrecursionlimit(4000)
TABLE = ("1RB0LE", "0LC0RA", "1LE0RD", "0RB---", "0LF0LD", "1LA0LF")
BITS = {"L": "1010", "I": "100", "O": "000", "x": "10", "j": "1", "z": "0"}
CLEAN = frozenset("LOI")


@dataclass(frozen=True)
class Visit:
    word: str
    death: int | None = None

    def prepend(self, prefix):
        death = None if self.death is None else len(prefix) + self.death
        return Visit(prefix + self.word, death)


def visit_batch(word, count):
    """Apply exactly count successive A visits, propagating carries in binary."""
    if count == 0:
        return Visit(word)
    if not word:
        digits = "".join("I" if b == "1" else "O" for b in f"{count:b}"[::-1])
        return Visit(digits)
    token, tail = word[0], word[1:]
    if token == "L":
        return visit_batch(tail, 2 * count).prepend("L")
    if token in "OI":
        carry, bit = divmod(count + (token == "I"), 2)
        return visit_batch(tail, carry).prepend("I" if bit else "O")
    if token == "z":
        return visit_batch("j" + tail, count - 1)
    if not tail:
        return Visit(visit_batch("", count + 1).word, 0)
    if token == "j":
        carry, bit = divmod(count - 1, 2)
        return finish_change(descend(tail), carry, "I" if bit else "O")
    assert token == "x", word
    following, suffix = tail[0], tail[1:]
    if following == "L":
        return visit_batch("x" + suffix, 2 * count).prepend("L")
    if following == "O":
        return visit_batch("O" + "x" + suffix, count - 1)
    assert following == "I", word
    return finish_change(descend(suffix), count - 1, "LO")


def descend(word):
    """The E visit with its fixed leading output removed."""
    n = len(word) - len(word.lstrip("L"))
    suffix = word[n:]
    if not suffix:
        return Visit("L" * n + "I", n)
    first, tail = suffix[0], suffix[1:]
    if first == "O":
        return Visit("L" * n + "j" + tail)
    assert first == "I", word
    if not tail:
        return Visit("L" * (n + 1), n)
    second, rest = tail[0], tail[1:]
    if second == "O":
        return Visit("L" * (n + 1) + rest, n)
    if second == "I":
        return Visit("L" * n + "Oj" + rest)
    assert second == "L", word
    return visit_batch("x" + rest, 1).prepend("L" * n + "O")


def finish_change(change, rest, prefix):
    after = visit_batch(change.word, rest)
    death = after.death if change.death is None else change.death
    return Visit(after.word, death).prepend(prefix)


def next_round(word):
    v = visit_batch(word, 1)
    if any(t not in CLEAN for t in v.word):
        return None
    clean = v.word.rstrip("O")
    # Adding x to a leading L run commutes x through all but the last L.
    # At a following I, the trailing 10 + 100 regroup as 1010 + 0.
    m = len(clean) - len(clean.lstrip("L"))
    if clean[m:m + 1] == "I":
        front = "L" * m + "Lz" + clean[m + 1:]
    else:
        front = "L" * m + "x" + clean[m:]
    assert expand(front) == "10" + expand(clean)
    return front, v.death


def expand(word):
    return "".join(BITS[t] for t in word)


def height(word):
    return tuple(accumulate((1 if t == "L" else -1 if t in "OI" else 0
                             for t in word), initial=0))


def need(word):
    """Return the three fuel bounds, for x, modified E and residual E modes."""
    x, e, zero = 1, 0, 0
    for token in reversed(word):
        if token == "O":
            x, e, zero = 2 * x + 1, 2 * e + 1, 0
        elif token == "I":
            x, e, zero = e + 1, zero, 4 * e + 2
        else:
            assert token == "L", word
            x, e, zero = (x + 1) // 2, (e + 1) // 2, 2 * (x - 1)
    return x, e, zero


def normalized_need(word):
    m = len(word) - len(word.lstrip("L"))
    mark, clean = word[m], word[m + 1:]
    x, e, _ = need(clean)
    return m, x if mark == "x" else 2 * e + (2 if mark == "z" else 1)


class Machine:
    def __init__(self):
        self.state = self.head = self.time = 0
        self.ones = set()

    def advance(self):
        row = TABLE[self.state]
        rule = row[3:] if self.head in self.ones else row[:3]
        assert rule != "---", (self.time, self.head)
        if rule[0] == "1":
            self.ones.add(self.head)
        else:
            self.ones.discard(self.head)
        self.head += 1 if rule[1] == "R" else -1
        self.state = ord(rule[2]) - ord("A")
        self.time += 1

    def outward_tape(self):
        assert self.state == 0 and self.ones and max(self.ones) < self.head
        return "".join("1" if i in self.ones else "0" for i in range(self.head, min(self.ones) - 1, -1))


def anchor(machine):
    while machine.time < 5848:
        machine.advance()
    raw = machine.outward_tape()
    assert raw[:4] == "0010"
    tail = raw[4:] + "00"
    word = []
    while "1" in tail:
        for t in "LOI":
            if tail.startswith(BITS[t]):
                word.append(t)
                tail = tail[len(BITS[t]):]
                break
        else:
            raise ValueError(tail)
    return "x" + "".join(word)


def blank_rounds(rounds):
    machine = Machine()
    word = anchor(machine)
    print("Raw round 9 anchor", machine.time, machine.head, word)
    hist = []
    for k in range(9, rounds + 1):
        m, demand = normalized_need(word)
        out = next_round(word)
        assert out, (k, word)
        revised, death = out
        hist.append((word, death, m, demand))
        if k <= 13 or k == rounds:
            print(f"round {k}: tokens={len(word)}, depth={m}, demand={demand}, death={death}")
        if k < 13:
            before = machine.head
            while not (machine.head == before + 2 and machine.state == 0
                       and max(machine.ones) < machine.head):
                assert machine.time < 150000, "raw budget"
                machine.advance()
            assert machine.outward_tape() == ("00" + expand(revised)).rstrip("0"), (k, revised)
            print("  raw return", machine.time, machine.head)
        word = revised
    violations = sum(len(compare(x, z)) for x, z in zip(hist[31:], hist[33:]))
    print("real-orbit height violations after round 40", violations)
    return hist


def compare(first, third):
    word, death = first[:2]
    later = third[0]
    if death is None:
        return []
    before, after = height(word), height(later)
    return [(p, a, b) for p, (a, b) in enumerate(zip(before, after))
            if p < death and b < a]


def synthetic(max_len, max_leading):
    violations = failures = valid = 0
    earliest_violation = earliest_failure = None
    for length in range(max_len + 1):
        for parts in product("LOI", repeat=length):
            tail = "".join(parts)
            if tail.endswith("O"):
                continue
            for lead in range(max_leading + 1):
                word = "L" * lead + "x" + tail
                try:
                    first = next_round(word)
                    if first is None:
                        continue
                    mid, d = first
                    second = next_round(mid)
                    if second is None:
                        failures += 1
                        earliest_failure = earliest_failure or (word, mid)
                        continue
                    third, _ = second
                    valid += 1
                    difference = compare((word, d), (third,))
                    if difference:
                        violations += 1
                        earliest_violation = earliest_violation or (word, mid, third, d, difference)
                except (AssertionError, RecursionError):
                    raise RuntimeError(f"batch or encoding inconsistency at {word!r}") from None
    print("synthetic two clean visits", valid, "height violations", violations, earliest_violation)
    print("synthetic one clean visit", failures, "first next-round failure", earliest_failure)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=64, choices=range(14, 129))
    parser.add_argument("--length", type=int, default=6, choices=range(1, 10))
    parser.add_argument("--leading", type=int, default=8, choices=range(1, 25))
    args = parser.parse_args()
    blank_rounds(args.rounds)
    synthetic(args.length, args.leading)
