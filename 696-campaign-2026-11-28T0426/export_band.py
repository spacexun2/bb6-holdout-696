"""Export the kernel-checked band's keys for the independent trip engine."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys


PREVIOUS = Path(__file__).resolve().parent.parent / "696-campaign-2026-11-28T0231"
sys.path.insert(0, str(PREVIOUS))
from band96 import enumeration, generate_graph


def main():
    with redirect_stdout(StringIO()):
        rows, _ = enumeration()
        windows = generate_graph()
    band_data = (PREVIOUS / "WideBand96Data.lean").read_text(encoding="utf-8")
    branches = re.findall(r"def lookup(\d+)_(\d+) \(i : Nat\) : BandRow :=\s+"
                          r"if i < (\d+) then ([^\n]+) else ([^\n]+)", band_data)
    leaves = {}
    for lo,hi,mid,left,right in branches:
        lo,hi,mid = int(lo),int(hi),int(mid)
        for first,last,entry in ((lo,mid,left),(mid,hi,right)):
            if last-first != 1:
                assert entry == f"lookup{first}_{last} i"
                continue
            match = re.fullmatch(r"⟨(\d+), (0x[0-9a-f]+), (none|some \d+), (\d+), (\d+)⟩", entry)
            assert match is not None and first not in leaves
            phase,mask,fringe,primary,rank = match.groups()
            leaves[first] = (int(phase), int(mask,16), None if fringe=="none" else int(fringe.split()[1]),
                             int(primary),int(rank))
    literal_rows = [leaves[i] for i in range(len(leaves))]
    assert rows == literal_rows, "generated suffix or transitions differ from checked Lean constants"
    prior = PREVIOUS.parent / "696-campaign-2026-11-28T0015" / "wide" / "OrientedData.lean"
    literal_words = re.findall(r'"([01]{121})"', prior.read_text(encoding="utf-8"))
    assert literal_words == [row[0] for row in windows], "121-cell words differ from checked Lean constants"
    output = Path(sys.argv[1])
    with output.open("w", encoding="ascii", newline="\n") as file:
        for index, (phase, mask, fringe, main, rank) in enumerate(rows):
            exterior = "".join(str(1-((mask >> j) & 1)) for j in range(95,-1,-1))
            suffix = exterior + windows[phase][0]
            assert len(suffix) == 217
            print(index, phase, rank, main, -1 if fringe is None else fringe, suffix, file=file)
    print(f"Exported {len(rows)} rows and checked all suffix words against the Lean literals.")


if __name__ == "__main__":
    main()
