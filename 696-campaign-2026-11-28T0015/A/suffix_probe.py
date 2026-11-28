"""Bounded, raw-transition suffix experiment for BB(6) holdout #696."""

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from time import monotonic


MACHINE = "1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB"
RULES = tuple(
    None if code == "---" else (int(code[0]), 1 if code[1] == "R" else -1, ord(code[2]) - 65)
    for row in MACHINE.split("_")
    for code in (row[:3], row[3:])
)
ANCHOR_STEPS = 2_594_120
ANCHOR_HEAD = -2114
ANCHOR_HIGH = 115
MAX_WIDTH = 220
MAX_STATES = 96
VISIT_FUEL = 1200
LOCAL_FUEL = 13_000_000
WALL_SECONDS = 40
CONTEXT = {"A": "11", "B": "110", "D": "1101", "F": "11010"}
TOKEN_CONTEXT = {"F": "11010", "B": "110101", "D": "1101011"}


@dataclass(frozen=True)
class Result:
    kind: str
    steps: int
    state: str
    head: int
    growth: int
    window: str | None
    saw_f: bool


class Budget:
    def __init__(self):
        self.deadline = monotonic() + WALL_SECONDS
        self.local_steps = 0

    def check(self, steps=0):
        self.local_steps += steps
        if self.local_steps > LOCAL_FUEL or monotonic() > self.deadline:
            raise SystemExit("Global transition or wall-clock budget exhausted")


def window_string(cells):
    return bytes(bit + ord("0") for bit in cells).decode("ascii")


def blank_anchor(budget):
    # Center the tape at coordinate zero. A write at the allocation boundary is an error.
    origin = 4096
    tape = bytearray(8192)
    head = high = low = origin
    state = 0
    completed_trips = -2
    for step in range(ANCHOR_STEPS):
        instruction = RULES[2 * state + tape[head]]
        assert instruction is not None, (step, head - origin, state)
        tape[head], move, state = instruction
        head += move
        assert 0 <= head < len(tape)
        if head < low:
            assert state == 0 and tape[head] == 0
            low = head
            completed_trips += 1
        if head > high:
            high = head
        if step % 16384 == 0:
            budget.check()
    assert (completed_trips, state, head - origin, high - origin) == (2112, 0, ANCHOR_HEAD, ANCHOR_HIGH)
    return window_string(tape[high - MAX_WIDTH + 1 : high + 1])


def visit(word, entry, budget, *, prefix=None, trace=None, whole_trip=False):
    """Run until the return past the old cut, absorbing A's forced left detour.

    prefix, if present, is a fresh synthetic left tape, starting in A on a
    blank just before the supplied bits. Check the first arrival before using
    it as a witness. With whole_trip stop at the next fresh left edge instead.
    """
    offset = 2 if prefix is None else len(prefix) + 1
    assert not whole_trip or prefix is not None
    left = ("01" if entry == "A" else "00") if prefix is None else "0" + prefix
    tape = bytearray(int(bit) for bit in left + word) + bytearray(VISIT_FUEL + 1)
    record = original_record = offset + len(word) - 1
    head = offset if prefix is None else 0
    state = ord(entry) - 65 if prefix is None else 0
    entered = prefix is None
    detour_remaining = 2 if entry == "A" and word[0] == "1" else 0
    saw_f = False
    local_start = 0
    for step in range(VISIT_FUEL + 1):
        if not entered and head == offset:
            assert chr(state + 65) == entry, (entry, prefix, chr(state + 65))
            assert state != 0 or tape[offset - 1] == 1
            entered = True
            local_start = step
        if trace is not None:
            trace.append((head - offset, chr(state + 65), tape[head]))
        saw_f |= state == 5
        instruction = RULES[2 * state + tape[head]]
        if instruction is None or step == VISIT_FUEL:
            budget.check(step)
            assert entered, (entry, prefix, step)
            kind = "halt" if instruction is None else "fuel"
            return Result(kind, step - local_start, chr(state + 65), head - offset,
                          record - original_record, None, saw_f)
        tape[head], move, state = instruction
        head += move
        record = max(record, head)
        if entered and detour_remaining:
            assert (head - offset, chr(state + 65)) == (
                (-1, "B") if detour_remaining == 2 else (0, "D")
            )
            detour_remaining -= 1
        elif entered and head < (0 if whole_trip else offset):
            if whole_trip:
                assert head == -1 and state == 0
            else:
                assert head == offset - 1
            budget.check(step + 1)
            new_word = window_string(tape[record - len(word) + 1 : record + 1])
            return Result("exit", step + 1 - local_start, chr(state + 65), head - offset,
                          record - original_record, new_word, saw_f)
        elif not entered:
            assert head >= 0
    raise AssertionError("Unreachable")


def ordinary_graph(seed, budget, *, clean_only=False):
    """Include B and guarded A; include D on 1 (D on 0 starts F from the left)."""
    parents = {seed: None}
    pending = deque([seed])
    operations = Counter()
    f_events = Counter()
    splits = adjacent_turns = 0
    witness = {}
    edges = {}
    while pending:
        word = pending.popleft()
        modes = "ABD" if word[0] == "1" else "AB"
        results = edges[word] = {mode: visit(word, mode, budget) for mode in modes}
        terminal_outputs = {(r.kind, r.growth, r.window) for r in results.values()}
        if len(terminal_outputs) > 1:
            splits += 1
            witness.setdefault("split", word)
        if word[0] == "0":
            adjacent_turns += 1
            witness.setdefault("adjacent", word)
            assert results["B"] == Result("exit", 1, "C", -1, 0, "1" + word[1:], False)
            if not clean_only:
                d = visit(word, "D", budget)
                assert d.saw_f
                witness.setdefault("D-starts-token", word)
        for mode, result in results.items():
            operations[(result.kind, result.growth)] += 1
            if result.kind != "exit":
                witness.setdefault(result.kind, (word, mode))
                continue
            if clean_only and result.saw_f:
                continue
            successor = result.window
            if successor in parents:
                continue
            if len(parents) == MAX_STATES:
                witness.setdefault("cap", (word, mode))
                continue
            parents[successor] = (word, mode)
            pending.append(successor)
        if clean_only:
            continue
        f = visit(word, "F", budget)
        if f.kind != "exit":
            status = f.kind
            witness.setdefault("F-" + status, word)
        elif any(r.kind == "exit" and (r.growth, r.window) == (f.growth, f.window)
                 for r in results.values()):
            status = "agree"
        else:
            status = "different"
            witness.setdefault("F-different", word)
        f_events[status] += 1
    return parents, operations, f_events, splits, adjacent_turns, witness, edges


def path_to(word, parents):
    moves = []
    while parents[word] is not None:
        word, move = parents[word]
        moves.append(move)
    return "".join(reversed(moves)) or "seed"


def show_witnesses(width, graph, budget):
    parents, _, _, _, _, witnesses, edges = graph
    for kind, item in witnesses.items():
        word, only_mode = item if isinstance(item, tuple) else (item, None)
        if only_mode is not None:
            modes = only_mode
        elif kind.startswith("F-"):
            modes = "F"
        elif kind.startswith("D-"):
            modes = "D"
        else:
            modes = "ABD" if word[0] == "1" else "AB"
        print(f"\nwidth={width}, {kind}, abstract path={path_to(word, parents)}, window={word}")
        for mode in modes:
            trace = []
            result = visit(word, mode, budget, prefix=CONTEXT[mode], trace=trace)
            assert result == (edges[word].get(mode) or visit(word, mode, budget))
            print(f"  original left stub={CONTEXT[mode]}, arrival={mode}: {result}")
            if result.kind == "halt":
                print("  trace:", " ".join(f"{p}:{q}{b}" for p, q, b in trace))


def compare_trip(word, mode, budget, *, prefix=None):
    prefix = CONTEXT[mode] if prefix is None else prefix
    local = visit(word, mode, budget)
    whole = visit(word, mode, budget, prefix=prefix, whole_trip=True)
    assert (whole.kind, whole.growth, whole.window) == (local.kind, local.growth, local.window)
    print(f"  {mode} | left={prefix} | local={local.steps} steps, {local.kind}, F={local.saw_f} | "
          f"full trip={whole.steps + len(prefix) + 1} steps, {whole.kind}, F={whole.saw_f} | "
          f"growth={whole.growth} | new prefix={whole.window[:24] if whole.window else '-'}")
    return whole


def verify_obstructions(anchor, budget):
    for width, repeats in ((154, 3), (155, 9)):
        word = anchor[-width:]
        print(f"\nWhole synthetic trips for width {width}, seed={word}")
        for k in range(repeats):
            print(f"  clean precursor {k + 1}/{repeats}:")
            result = compare_trip(word, "A", budget)
            assert result.kind == "exit" and not result.saw_f
            word = result.window
        print(f"  source after A^{repeats}: {word}")
        a = compare_trip(word, "A", budget)
        b = compare_trip(word, "B", budget)
        if width == 154:
            assert word.startswith("0110") and not a.saw_f and not b.saw_f
            assert a.window != b.window and b.window == "1" + word[1:]
        else:
            assert word.startswith("101100") and a.kind == "exit" and not a.saw_f
            assert b.kind == "halt" and b.head == 5 and b.saw_f
        print("  possible phases of a token begun to the left (separate stubs):")
        for mode, prefix in TOKEN_CONTEXT.items():
            compare_trip(word, mode, budget, prefix=prefix)


def audit_whole_trips(width, graph, budget):
    """Check whether the chosen concrete left stubs re-enter after an exit."""
    _, _, _, _, _, _, edges = graph
    checked = 0
    for word, visits in edges.items():
        for mode, local in visits.items():
            full = visit(word, mode, budget, prefix=CONTEXT[mode], whole_trip=True)
            checked += 1
            assert (full.kind, full.growth, full.window, full.saw_f) == (
                local.kind, local.growth, local.window, local.saw_f
            ), (width, word, mode, local, full)
    print(f"width {width}: full stub trips agree with all {checked} probed ordinary contacts")


def audit_cycle(width, graph):
    parents, _, _, splits, turns, witnesses, edges = graph
    assert splits == turns == 0 and not ({"halt", "fuel", "cap"} & witnesses.keys())
    seed = word = next(iter(parents))
    growths = []
    for _ in parents:
        result = edges[word]["A"]
        word = result.window
        growths.append(result.growth)
        if word == seed:
            break
    assert word == seed and len(growths) == len(parents)
    print(f"width {width}: anchored cycle of {len(growths)} windows, growths={growths}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-width", type=int, default=20)
    parser.add_argument("--max-width", type=int, default=180)
    parser.add_argument("--witness", type=int, nargs="*", default=[30, 100])
    args = parser.parse_args()
    if not 1 <= args.min_width <= args.max_width <= MAX_WIDTH:
        parser.error(f"expected 1 <= min-width <= max-width <= {MAX_WIDTH}")
    budget = Budget()
    anchor = blank_anchor(budget)
    print(f"anchor: trips=2112, steps={ANCHOR_STEPS}, state=A, head={ANCHOR_HEAD}, right record={ANCHOR_HIGH}")
    print(f"bounds: widths={args.min_width}..{args.max_width}, states/width={MAX_STATES}, "
          f"fuel/visit={VISIT_FUEL}, local fuel={LOCAL_FUEL}, wall={WALL_SECONDS}s")
    print("W    set  split adjacent halt fuel cap  growths    F-agree F-diff F-halt F-fuel clean-set cap")
    saved = []
    audited = []
    for width in range(args.min_width, args.max_width + 1):
        graph = ordinary_graph(anchor[-width:], budget)
        clean = ordinary_graph(anchor[-width:], budget, clean_only=True)
        parents, counts, f_events, splits, turns, witnesses, _ = graph
        growths = ",".join(str(g) for g in sorted(g for (kind, g) in counts if kind == "exit"))
        n_halt = sum(count for (kind, _), count in counts.items() if kind == "halt")
        n_fuel = sum(count for (kind, _), count in counts.items() if kind == "fuel")
        print(f"{width:3} {len(parents):5} {splits:6} {turns:8} {n_halt:4} {n_fuel:4} "
              f"{'yes' if 'cap' in witnesses else '-':>3}  {growths:<10} "
              f"{f_events['agree']:6} {f_events['different']:6} {f_events['halt']:6} {f_events['fuel']:6} "
              f"{len(clean[0]):9} {'yes' if 'cap' in clean[5] else '-'}")
        if width in args.witness:
            saved.append((width, graph))
        if width in {30, 100, 154, 155}:
            audited.append((width, graph))
    print()
    for width, graph in audited:
        audit_whole_trips(width, graph, budget)
        if width in {30, 100}:
            audit_cycle(width, graph)
    for width, graph in saved:
        show_witnesses(width, graph, budget)
    verify_obstructions(anchor, budget)
    print(f"\nReplayed {budget.local_steps} local transition steps.")


if __name__ == "__main__":
    main()
