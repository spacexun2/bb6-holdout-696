"""Regenerate the note's numerical macros from its standalone evidence tree."""

import argparse
import csv
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


def run(root, path, *args, node=False):
    cmd = ["node"] if node else [sys.executable, "-B"]
    result = subprocess.run([*cmd, path, *args], cwd=root, check=True,
                            capture_output=True, text=True, encoding="utf-8", timeout=180)
    return result.stdout


def match(pattern, source):
    found = re.search(pattern, source, re.MULTILINE)
    if not found:
        raise ValueError(f"Missing evidence for {pattern!r}")
    return found.groups()


def entries(bundle):
    root = bundle / "696-restart-2026-12-01"
    code = root / "codex"
    profile = root / "reviews/renormalization-scout"
    verify = {}
    closure = run(root, "codex/left_window_probe.py")
    states, edges, f_reads = match(r"states: (\d+) transitions: (\d+) F reads: (\d+)", closure)
    verify.update(ClosureStates=int(states), ClosureEdges=int(edges), ClosureFReads=int(f_reads))

    left = (code / "FirstFailure.lean").read_text(encoding="utf-8")
    anchor_step, anchor_trip, anchor_cut, anchor_q = match(
        r"run (\d+) Wide\.blankForSeed = some c ∧ c\.state = \.a ∧ c\.head = -(\d+) ∧\s+"
        r"leftGuard c\.right\.tail 0 (\d+) ∧ c\.right\.getD (\d+) false", left)
    seed_audit = run(root, "cc/lend_check.js", node=True)
    assert f"trip-{anchor_trip} window in Explorer-seed closure: true" in seed_audit
    assert "same set as Explorer seed: true" in seed_audit
    with (code / "contact-60b.tsv").open(encoding="ascii", newline="") as file:
        all_rows = [{key: int(value) for key, value in row.items()}
                    for row in csv.DictReader(file, delimiter="\t")]
    raw_anchor = all_rows[0]
    complete = [row for row in all_rows if row["nextTrip"] >= 0]
    verify.update(AnchorStep=int(anchor_step), AnchorTrip=int(anchor_trip), AnchorCut=int(anchor_cut),
                  ContactStep=raw_anchor["steps"], ContactTrip=raw_anchor["trip"],
                  AnchorQ=int(anchor_q), AnchorM=raw_anchor["M"], RegularIntervals=len(complete),
                  SampleMin=min(min(r["Q"], r["nextQ"] - r["beta"]) for r in complete))
    assert raw_anchor["Q"] == int(anchor_q)

    marker = run(root, "codex/marker_compensation.py")
    (added,) = match(r"new large-retreat one-interval certificates: (\d+)", marker)
    full, total, prefix = match(
        r"60B two endpoints certified 16 windows / available: \d+ (\d+) "
        r"weakest full / prefix bound: (-?\d+) (-?\d+)", marker)
    verify.update(AddedCuts=int(added), FullWindows=int(full), WindowTotal=f"{int(total):+d}",
                  WindowPrefix=int(prefix))

    lead = run(root, "codex/lead_closure.py")
    first, second, first_end, second_end, wall_end = match(
        r"1638 \(258, 1\) \((\d+), (\d+)\) \((\d+), (\d+)\) 805 (\d+)", lead)
    (sharp1,) = match(r"final blip: \(50, 1, \d+, \d+, (\d+)\)", lead)
    (sharp2,) = match(r"final blip: \(34, 6, \d+, \d+, (\d+)\)", lead)
    verify.update(LeadBefore=f"({first},{second})", LeadAfter=f"({first_end},{second_end})",
                  LeadWallAfter=int(wall_end), FirstSharp=int(sharp1), SecondSharp=int(sharp2))

    forward = run(root, "codex/wall_schedule.py")
    projection = run(root, "codex/window_wall_split.py")
    assert "anchor to alternating cycle, normalized distance:" in projection
    old, new = match(r"anchor projection witness, M initial/after first five/after 16 losses: \d+ (\d+) (\d+)", forward)
    verify["ForwardLoss"] = int(old) - int(new)

    reverse = run(root, "reviews/reverse-independent/replay.mjs", node=True)
    (risk,) = match(r"^Contact \d+: (\{.*\})$", reverse)
    (loss,) = match(r"^First Q<34: (\{.*\})$", reverse)
    (end,) = match(r"^Final: (\{.*\})$", reverse)
    risk, loss, end = map(json.loads, (risk, loss, end))
    assert end["fVisits"] == 0
    verify.update(ReverseIntervals=end["contacts"], ReverseEntryQ=risk["Q"], ReverseEntryS=risk["s"],
                  ReverseFirstQ=loss["Q"], ReverseLossStep=loss["step"], ReverseEndQ=end["Q"])

    clock = run(root, "reviews/right-clock-2026-12-01/check.py")
    (word,) = match(r"anchor: raw steps=\d+, head=-\d+, right word=(0x[0-9a-f]+)", clock)
    (cell,) = match(r"first edited physical offset=(\d+)", clock)
    clocks = [int(r["clock"]) for r in all_rows[:2]]
    assert tuple(clocks) == (4, 3)
    verify.update(AnchorRightWord=word, EditedCell=int(cell), FarSchedules=2 ** sum(clocks))

    age = run(root, "codex/cohort_age.py", "codex/cohort-age.tsv", "6500000")
    assert "fixed-coordinate e = 13 relative e = 2" in age
    with (code / "cohort-age.tsv").open(encoding="ascii", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    verify.update(CohortRows=len(rows), CohortCount=len({r["id"] for r in rows}))

    probe = runpy.run_path(str(profile / "measure.py"))
    deep_pairs = []
    for line in (profile / "snapshots.tsv").read_text(encoding="ascii").splitlines()[1:]:
        _, _, left, right, tape = probe["snapshot"](line)
        segments = probe["segments"](left, tape)
        depths = [right - s.left for s in segments[:-1]]
        deep_pairs.extend((a, b) for a, b in zip(depths, depths[1:]) if a >= 12_000)
    assert deep_pairs and all((31*a + 12)//25 != b and (5*a + 2)//4 != b for a, b in deep_pairs)
    verify["DeepPairs"] = len(deep_pairs)
    return verify


def latex(data):
    def format_number(value):
        return f"{value:,}".replace(",", r"\,") if isinstance(value, int) else value

    return "% Generated from the anchored certificates and archived evidence.\n" + "".join(
        rf"\newcommand{{\{key}}}{{{format_number(value)}}}" + "\n" for key, value in data.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="extracted evidence directory")
    parser.add_argument("--write", type=Path, help="write numerical macros to this file")
    args = parser.parse_args()
    numbers = entries(args.bundle.resolve())
    rendered = latex(numbers)
    if args.write:
        args.write.write_text(rendered, encoding="ascii", newline="\n")
    else:
        frozen = Path(__file__).with_name("numbers.tex").read_text(encoding="ascii")
        if rendered != frozen:
            raise SystemExit("The regenerated numbers differ from numbers.tex.")
    print(json.dumps(numbers, indent=2))
    print(f"{len(numbers)} numerical macros verified.")


if __name__ == "__main__":
    main()
