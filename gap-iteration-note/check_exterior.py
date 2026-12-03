"""Reproduce the finite exterior checks from the extracted evidence bundle."""

import argparse
import csv
import hashlib
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile


BASE = "009aae7f5a47b15c1b4020c433683840544fd27b"
TABLE = Path(__file__).with_name("EXTERIOR-ARTIFACTS.tsv")
WORKTREE = Path("696-restart-2026-12-01", "codex")
OVERNIGHT = WORKTREE / "overnight-2026-12-02"
ANCHOR_SOURCE = "residue-2026-12-02/anchor/tape-4059.bits"
ANCHOR = WORKTREE / ANCHOR_SOURCE
ENDPOINTS = WORKTREE / "packed-cut-2026-12-02/endpoints"
ARCHIVE_DIRS = {"overnight": "evidence/", "codex": "evidence/related/",
                "base-git": "evidence/base/", "paper": "evidence/related/"}
OVERLAY_DIRS = {"overnight": OVERNIGHT, "codex": WORKTREE, "base-git": Path(), "paper": Path()}
# The anchor is a bare bit word. The bundle reserves .bits for tapes with a header.
ARCHIVE_NAMES = {
    ("codex", ANCHOR_SOURCE): "residue-2026-12-02/anchor/tape-4059.txt",
    ("paper", "gap-iteration-note/SCHEDULE.md"): "family-roots-2026-12-02/SCHEDULE.md",
}
SOURCES = re.compile(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*")
FORBIDDEN = (
    re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff\U00020000-\U000323af]"),
    re.compile(r"(?<![\w])[A-Z]:[/\\]|/(?:home|Users)/[^/\s]+/|Codex-" + r"(?:Workspaces|Caches)|\bad" + r"min\b", re.I),
    re.compile(r"(?<![\w.+-])[\w.+-]{1,64}@[\w.-]{1,253}\.[A-Za-z]{2,}"),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inventory():
    with TABLE.open(encoding="ascii", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    members = set()
    for row in rows:
        origin, source, member = row["origin"], row["original_path"], row["archive_member"]
        archive_name = ARCHIVE_NAMES.get((origin, source), source)
        require(origin in ARCHIVE_DIRS and SOURCES.fullmatch(source) and
                all(part not in {".", ".."} for part in source.split("/")) and
                member == ARCHIVE_DIRS[origin] + archive_name and member.casefold() not in members and
                re.fullmatch(r"[0-9a-f]{64}", row["sha256"]), f"Bad exterior inventory entry: {member}")
        members.add(member.casefold())
    require(rows, "Empty exterior inventory")
    return rows


def verified(row, data):
    member = row["archive_member"]
    require(hashlib.sha256(data).hexdigest() == row["sha256"], f"Exterior evidence digest differs: {member}")
    require(not any(pattern.search(data.decode("utf-8-sig")) for pattern in FORBIDDEN),
            f"Exterior evidence contains excluded text: {member}")
    return data


def from_sources(row, stage, base_repo):
    name = row["original_path"]
    if row["origin"] == "base-git":
        return subprocess.check_output(["git", "-C", str(base_repo), "show", f"{BASE}:{name}"], timeout=30)
    if row["origin"] == "paper":
        return (TABLE.parent.parent / name).read_bytes()
    root = stage if row["origin"] == "overnight" else stage.parent
    return (root / name).read_bytes()


def collect(bundle, stage, base_repo, rows):
    payload = [(bundle / row["archive_member"], verified(row, from_sources(row, stage, base_repo)))
               for row in rows]
    for target, data in payload:
        require(not target.exists() or target.read_bytes() == data,
                f"Existing evidence differs: {target.relative_to(bundle).as_posix()}")
    for target, data in payload:
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            with target.open("xb") as stream:
                stream.write(data)
    print(f"Collected {len(payload)} pinned exterior evidence members. Copy this checker and its TSV into gap-iteration-note/.")


def check_anchor(root):
    # Use the archived literal table, without the old interpreter's trace allocation.
    controls = runpy.run_path(str(root / OVERNIGHT / "regime/audit/controls.py"))
    rules = controls["RULE"]
    instructions = [None if (action := rules[q + str(bit)]) == "---" else
                    (int(action[0]), 1 if action[1] == "R" else -1, 2 * (ord(action[2]) - ord("A")))
                    for q in "ABCDEF" for bit in (0, 1)]
    expected = (root / ANCHOR).read_bytes().strip()
    trips, record, count = 4059, 143, 9_224_817
    require(len(expected) == trips + record + 1, "Unexpected saved anchor span")
    tape = bytearray(len(expected))
    head = left = right = trips
    state = 0
    for _ in range(count):
        action = instructions[state + tape[head]]
        if action is None:
            raise ValueError("Undefined instruction before the saved blank anchor")
        tape[head], direction, state = action
        head += direction
        if not 0 <= head < len(tape):
            raise ValueError("Blank replay left the saved anchor span")
        if head < left:
            require(state == 0 and tape[head] == 0, "New left frontier is not a fresh A0")
            left = head
        if head > right:
            right = head
    require((left, head, right, state) == (0, 0, len(tape) - 1, 0) and
            bytes(cell + ord("0") for cell in tape) == expected, "Blank replay differs from the saved anchor")
    print(f"Blank anchor: {count:,} instructions, head -{trips}, record {record}, all {len(tape):,} cells agree.")


def run(root, script, markers, verbose):
    path = root / script
    # -I excludes user startup tools; add just the archived script directory for sibling imports.
    driver = ("import runpy, sys; folder, script = sys.argv[1:]; "
              "sys.path.insert(0, folder); sys.argv[:] = [script]; runpy.run_path(script, run_name='__main__')")
    cmd = [sys.executable, "-I", "-B", "-X", "utf8", "-c", driver, str(path.parent), str(path)]
    result = subprocess.run(cmd, cwd=path.parent, capture_output=True, text=True, encoding="utf-8", timeout=120)
    if result.returncode:
        raise RuntimeError(f"{script.name} failed:\n{result.stdout}{result.stderr}")
    for marker in markers:
        require(marker in result.stdout, f"Expected output missing in {script.name}: {marker}")
    if verbose:
        print(f"--- {script.as_posix()} ---")
        print(result.stdout.rstrip())


def audit(root, verbose):
    check_anchor(root)
    run(root, WORKTREE / "packed-cut-2026-12-02/review/audit_anchor.py",
        ("12 extracted target words; 12 clock lists checked.", "Nonnegative budgets: [1, 7, 10, 1]"), verbose)
    admission_tables = [root / ENDPOINTS / name for name in ("WIDE-ADMISSIONS.tsv", "ARTIFICIAL-WIDE.tsv")]
    original = [table.read_text(encoding="ascii") for table in admission_tables]
    for table in admission_tables:
        table.unlink()  # Only temporary overlay copies, so a stale table cannot pass the rerun.
    run(root, ENDPOINTS / "wide_admission.py",
        ("82 ABD:", "Row 491: all six right-neighbor images"), verbose)
    require([table.read_text(encoding="ascii") for table in admission_tables] == original,
            "Regenerated admission tables differ from the archived rows")
    run(root, WORKTREE / "residue-2026-12-02/main/right_history.py",
        ("backward/forward instances; maximum 5 transitions, final packed width 448",), verbose)
    print("Endpoints: 12 anchor lanes and clock lists checked; both admission tables reproduced.")
    run(root, WORKTREE / "family-roots-2026-12-02/projection/check.py",
        ("Rows surviving a clean preceding right trim: [296, 367, 490, 494, 506]",), verbose)
    run(root, OVERNIGHT / "schedule/visible/check.py",
        ("19 rows / 51 retained visits; 0/5 prior-right rows and 2/16 total candidates.",
         "Real short replay 4059..4345", "blank reachability unproved."), verbose)
    run(root, OVERNIGHT / "schedule/visible_neighbor.py",
        ("Projected first cuts (including state labels): 13",
         "Offset-25 reset's possible successor offsets: [[25], [22], [17], [12], [9], [6], [3]]"), verbose)
    print("Visible/positive contacts: 2 of 16 candidates in the retained component; offset 25 advances to offset 3.")
    run(root, OVERNIGHT / "schedule/boundary-audit/check.py",
        ("246 labelled edges agree with archive, 19 rows / 51 retained labels",
         "PASS: no packed f=K case for either physical seed"), verbose)
    run(root, OVERNIGHT / "schedule/boundary-audit/check_idea.py",
        ("415: 568 word/clock pairs, 113 words", "First actual 415 fold: 4169 0x4242d7 2 3 2",
         "(501856, 510116, 514311)"), verbose)
    print("Boundary equality: 246 projections agree; 568 word/clock pairs and 113 words checked; first raw fold at trip 4,169.")
    print("Scope: finite replays and enumeration. The physical ancestry implications are written proofs; Lean was not rebuilt. Synthetic starts have unproved blank reachability.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="extracted bundle root containing evidence/")
    parser.add_argument("--collect-from", type=Path, metavar="OVERNIGHT",
                        help="copy the hashed original inputs into the bundle without replacing existing members")
    parser.add_argument("--base-repo", type=Path, help=f"local Git checkout containing {BASE} (for --collect-from)")
    parser.add_argument("--verbose", action="store_true", help="show output of archived checkers")
    args = parser.parse_args()
    if bool(args.collect_from) != bool(args.base_repo):
        parser.error("--collect-from and --base-repo are required together")
    rows = inventory()
    if args.collect_from:
        collect(args.bundle, args.collect_from, args.base_repo, rows)
        return
    with tempfile.TemporaryDirectory(prefix="bb6-exterior-") as directory:
        root = Path(directory)
        for row in rows:
            data = verified(row, (args.bundle / row["archive_member"]).read_bytes())
            target = root / OVERLAY_DIRS[row["origin"]] / row["original_path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        print(f"Verified {len(rows)} exterior evidence digests; Wide tables pinned to {BASE}.")
        audit(root, args.verbose)


if __name__ == "__main__":
    main()
