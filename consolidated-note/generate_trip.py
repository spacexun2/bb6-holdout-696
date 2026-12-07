"""Recreate the literal tape rows in the opening example, with no external inputs."""

from pathlib import Path
import sys

RULES = {
    "A": ("1RB", "1LB"), "B": ("1LC", "0RD"), "C": ("0LE", "1LA"),
    "D": ("0RF", "1RA"), "E": ("1LE", "0LA"), "F": (None, "0RB"),
}


def rows():
    ones = set()
    head = record = clock = 0
    state = "A"
    starts, turn = [], None

    def tape():
        return "".join("1" if cell in ones else "0" for cell in range(-3, 6))

    for trip in range(4):
        assert state == "A" and all(cell > head for cell in ones)
        starts.append((clock, head, record, tape()))
        if trip == 3:
            break
        start = head
        for _ in range(40):
            bit = int(head in ones)
            instruction = RULES[state][bit]
            if instruction is None:
                raise ValueError("Unexpected halt in the example")
            if trip == 1 and state == "B" and bit == 0 and turn is None:
                turn = (clock, head, tape())
            write, move, state = instruction
            if write == "1":
                ones.add(head)
            else:
                ones.discard(head)
            head += 1 if move == "R" else -1
            record = max(record, head)
            clock += 1
            if state == "A" and head == start - 1:
                break
        else:
            raise ValueError("Trip exceeded example bound")
    return starts, turn


def latex():
    starts, turn = rows()
    header = r"   Tape coordinate & & " + " & ".join(f"${i}$" for i in range(-3, 6))
    lines = [header + r" \\", r"   \midrule"]
    for label, (clock, head, bits), state in (
        ("Blank start", (starts[0][0], starts[0][1], starts[0][3]), "A"),
        ("Trip 1 starts", (starts[1][0], starts[1][1], starts[1][3]), "A"),
        ("Before turn", turn, "B"),
        ("Trip 1 returns", (starts[2][0], starts[2][1], starts[2][3]), "A"),
    ):
        cells = [r"\boxed{" + bit + r"}^{" + state + "}" if cell == head else bit
                 for cell, bit in zip(range(-3, 6), bits)]
        zero_positions = [str(i) for i, bit in zip(range(-3, 6), bits) if bit == "0"]
        zeros = "$" + ",".join(zero_positions) + "$"
        lines.append("   " + label + f" & ${clock}$ & "
                     + " & ".join(f"${value}$" for value in cells) + " & " + zeros + r" \\")
    return "\n".join(lines)


def main():
    path = Path(__file__).with_name("main.tex")
    original = path.read_text(encoding="utf-8")
    before, tail = original.split("% BEGIN GENERATED TAPE ROWS\n")
    actual, after = tail.split("% END GENERATED TAPE ROWS\n")
    expected = latex() + "\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(before + "% BEGIN GENERATED TAPE ROWS\n" + expected
                        + "% END GENERATED TAPE ROWS\n" + after, encoding="utf-8", newline="\n")
    elif sys.argv[1:] or actual != expected:
        raise SystemExit("Tape rows differ. Refresh with --write.")
    for trip, snapshot in enumerate(rows()[0]):
        print(trip, *snapshot)
    print("turn", *rows()[1])


if __name__ == "__main__":
    main()
