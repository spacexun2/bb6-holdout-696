"""Generate the fresh-start plot from the literal machine in generate_trip.py."""

from pathlib import Path
import sys

from generate_trip import RULES


def frames(count=41):
    ones = set()
    pos = clock = record = 0
    state = "A"
    result = []
    for trip in range(count):
        if (pos, state) != (-trip, "A") or any(x <= pos for x in ones):
            raise ValueError("Unexpected fresh start")
        result.append((pos, clock, record, frozenset(ones)))
        if trip + 1 == count:
            return result
        for _ in range(2_000):
            instr = RULES[state][int(pos in ones)]
            if instr is None:
                raise ValueError("Halt within the illustrated prefix")
            write, move, state = instr
            (ones.add if write == "1" else ones.discard)(pos)
            pos += 1 if move == "R" else -1
            clock += 1
            record = max(pos, record)
            if pos == -trip - 1 and state == "A":
                break
        else:
            raise ValueError("Unexpected trip length")


def latex(sequence):
    left, right = sequence[-1][0], max(f[2] for f in sequence)
    # In trip 12 both input cells are zero, so their exclusive-or is zero.
    assert 2 not in sequence[12][3] and 5 not in sequence[12][3] and 2 in sequence[13][3]
    axis = r"\TapeRow{}{" + "".join(
        r"\TapeTick{" + str(x) + "}" if x % 10 == 0 else r"\TapeTick{}"
        for x in range(left, right + 1)
    ) + "}"
    return axis + "\n" + "\n".join(
        r"\TapeRow{" + (str(k) if k % 5 == 0 or k in (12, 13) else "") + "}{" +
        "".join(r"\TapeHead" if x == h else r"\TapeOne" if x in bits else r"\TapeZero"
                for x in range(left, right + 1)) + "}"
        for k, (h, _, _, bits) in enumerate(sequence)
    )


def main():
    path = Path(__file__).with_name("main.tex")
    before, middle = path.read_text(encoding="utf-8").split("% BEGIN GENERATED SPACE-TIME\n")
    actual, after = middle.split("% END GENERATED SPACE-TIME\n")
    sequence = frames()
    expected = latex(sequence) + "\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(before + "% BEGIN GENERATED SPACE-TIME\n" + expected
                        + "% END GENERATED SPACE-TIME\n" + after, encoding="utf-8", newline="\n")
    elif sys.argv[1:] or actual != expected:
        raise SystemExit("Plot data differ. Refresh with --write.")
    print("Fresh starts:", len(sequence), "last head, clock, right record:", sequence[-1][:3])


if __name__ == "__main__":
    main()
