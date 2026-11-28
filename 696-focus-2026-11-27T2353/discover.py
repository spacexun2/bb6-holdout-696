"""Independently derive the #696 cycle from the raw transition table.

No expected window is read from another repository. Position zero is the
moving left cut of the right window, and coordinates within a visit stay fixed
until it returns. Unsafe inputs are classified by a machine stop or a timeout.
"""
import argparse
import json
from pathlib import Path


MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
WIDTH = 100
RULES = tuple(
    None if code == "---" else (int(code[0]), 1 if code[1] == "R" else -1, ord(code[2]) - ord("A"))
    for row in MACHINE.split("_") for code in (row[:3], row[3:])
)


def checkpoints(n, observe=None):
    """The initial left excursion is indexed -1. Trip 0 starts at cell -1."""
    first = n + 100
    tape = bytearray(2 * first + 4096)
    lo = hi = head = first
    q = steps = 0
    for k in range(-1, n + 1):
        if observe is not None:
            observe(k, steps, tape, lo, hi)
        while head >= lo:
            rule = RULES[2 * q + tape[head]]
            assert rule is not None, (k, steps, head - first)
            tape[head], dx, q = rule
            head += dx
            steps += 1
            if head > hi:
                hi = head
            assert 0 <= head < len(tape) and steps <= 60_000_000, "raw budget"
        assert q == 0 and head == lo - 1
        lo -= 1
        word = "".join(str(bit) for bit in tape[hi-WIDTH+1:hi+1])
        yield k, steps, lo - first, hi - first, word


def visit(word, start, fuel=1000):
    """A genuine entry on the cut; B/D/F are supported without a left stub."""
    assert start in "BDF"
    tape = bytearray(int(bit) for bit in word) + bytearray(fuel + 2)
    head = 0
    high = WIDTH - 1
    q = ord(start) - ord("A")
    reads = []
    for n in range(fuel):
        reads.append((head, chr(q + ord("A")), tape[head]))
        rule = RULES[2 * q + tape[head]]
        if rule is None:
            return {"halt": n, "head": head, "reads": reads}
        tape[head], dx, q = rule
        head += dx
        if head < 0:
            return {"steps": n+1, "exit": chr(q + ord("A")), "growth": high-(WIDTH-1),
                    "window": "".join(str(bit) for bit in tape[high-WIDTH+1:high+1])}
        high = max(high, head)
    return {"timeout": fuel}


def cycle(seed):
    windows = []
    w = seed
    while w not in windows:
        windows.append(w)
        assert len(windows) <= 25 and w.startswith("1")
        entry = visit(w, "D")
        w = entry["window"]
    assert w == seed and len(windows) == 12
    return [{"window": w, **{q:visit(w,q) for q in "BDF"}} for w in windows]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trip", type=int, default=2112, choices=range(2112, 3501))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    trail = list(checkpoints(args.trip))
    k, t, lo, hi, w = trail[2113]  # initial -1 plus trips 0..2112
    entries = cycle(w)
    hits = [row for row in trail if row[-1] in {entry["window"] for entry in entries}]
    print("Raw seed:", k, t, lo, hi, w)
    print("Earliest hit:", hits[0])
    for i, e in enumerate(entries):
        print(i, e["window"][:5],
              *((q, e[q].get("steps", e[q].get("halt")), e[q].get("window","") == entries[(i+1)%12]["window"],
                 e[q].get("growth"), e[q].get("exit")) for q in "BDF"))
    if args.output:
        args.output.write_text(json.dumps({"checkpoint": [k, t, lo, hi],
                                           "entries": entries}, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
