"""Generate the short producer examples from the literal transition table."""

from pathlib import Path
import sys

from generate_trip import RULES


def play(gap):
    # Tape begins at H=0; the fourth zero closes the scan.
    input_word = "110" + "1" * (gap - 1) + "0" + "1110"
    y = 3 + gap
    ones = {x for x, bit in enumerate(input_word, start=1) if bit == "1"}
    clock, head, state = 0, 0, "A"
    rows, producer_finished = [], False

    def snapshot(event):
        return (event, clock, head, state, "".join(str(int(x in ones)) for x in range(-3, 15)))

    rows.append(snapshot("Producer starts"))
    for _ in range(200):
        bit = int(head in ones)
        if not producer_finished and state == "A" and head == -1:
            assert y not in ones and y + 1 not in ones
            rows.append(snapshot("Producer returns"))
            producer_finished = True
        elif producer_finished and head == y:
            rows.append(snapshot(r"First arrival at \(y\)"))
            if state != "D":
                return y, rows
        elif producer_finished and state == "A" and bit == 0 and head < -1:
            rows.append(snapshot("Fresh start"))
        instruction = RULES[state][bit]
        if instruction is None:
            assert producer_finished and state == "F" and head == y + 1
            rows.append(snapshot("F0"))
            return y, rows
        write, move, state = instruction
        (ones.add if write == "1" else ones.discard)(head)
        head += 1 if move == "R" else -1
        clock += 1
    raise ValueError("Example did not finish within its short instruction budget")


def latex():
    blocks = []
    for gap, expected_state in ((5, "D"), (6, "A")):
        y, rows = play(gap)
        arrival = next(row for row in rows if row[0].startswith("First"))
        assert arrival[2:4] == (y, expected_state)
        blocks.append(
            r"\begin{tabular}{@{}lrrll@{}}" + "\n" +
            rf"\multicolumn{{5}}{{@{{}}l}}{{\(H=0,\ a=3,\ E=(3,{y}),\ y={y}\)}} \\" + "\n" +
            r"\toprule Event & Clock & Head & State & Cells \( -3,\ldots,14\) \\" + "\n" +
            r"\midrule"
        )
        for event, clock, head, state, tape in rows:
            if event == "Producer returns":
                pair = y + 3  # The displayed interval starts at -3.
                tape = tape[:pair] + r"\underline{" + tape[pair:pair + 2] + "}" + tape[pair + 2:]
            blocks.append(rf"{event} & {clock} & \({head}\) & {state} & \texttt{{{tape}}} \\")
        blocks.append("\\bottomrule\n\\end{tabular}")
        if gap == 5:
            blocks.append(r"\par\smallskip")
    return "\n".join(blocks) + "\n"


def main():
    path = Path(__file__).with_name("main.tex")
    start, stop = "% BEGIN GENERATED PRODUCER FIGURE\n", "% END GENERATED PRODUCER FIGURE\n"
    before, rest = path.read_text(encoding="utf-8").split(start)
    actual, after = rest.split(stop)
    expected = latex()
    if sys.argv[1:] == ["--write"]:
        path.write_text(before + start + expected + stop + after, encoding="utf-8", newline="\n")
    elif sys.argv[1:] or actual != expected:
        raise SystemExit("Producer figure differs. Refresh with --write.")
    for gap in (5, 6):
        print(gap, play(gap))


if __name__ == "__main__":
    main()
