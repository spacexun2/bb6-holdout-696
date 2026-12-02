"""Build and audit the evidence archive for the #696 first-wall paper."""

import argparse
import gzip
import hashlib
from pathlib import Path, PurePosixPath
import re
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


STAGE = "696-restart-2026-12-01"
LIMIT = 300_000_000
MANIFEST = "MANIFEST.sha256"
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_release import public_text


STAGE_FILES = """
cc/lend_check.js
note-evidence/LEAN-AUDIT.txt note-evidence/NUMBERS-AUDIT.txt
codex/FirstFailure.lean codex/FirstWallAnchor.lean codex/LeadClosure.lean
codex/MarkerBudget.lean codex/ReverseContacts.lean codex/RightSpan.lean
codex/SegmentSpan.lean codex/WallBudget.lean codex/WindowSplit.lean
codex/anchor_left_path.py codex/cohort_age.py codex/cohort-age.tsv
codex/contact-60b.tsv codex/contact-short.tsv codex/lead_closure.py
codex/left_window_probe.py codex/lucas_sources.py codex/marker_compensation.py
codex/raw_wall_witness.py codex/reverse_contacts.py codex/reverse-witness.bin
codex/reverse-witness.json codex/right_dependency.py
codex/trace_cohort_age.py codex/wall_budget.py codex/wall_schedule.py
codex/window_wall_split.py
reviews/wall-algebra/check.py reviews/reverse-independent/replay.mjs
reviews/right-clock-2026-12-01/check.py reviews/right-clock-2026-12-01/ClockCheck.lean
reviews/renormalization-scout/capture.cpp reviews/renormalization-scout/measure.py
reviews/renormalization-scout/snapshots.tsv reviews/renormalization-scout/tape-2117.bits.gz
reviews/renormalization-scout/tape-1000000.bits.gz
reviews/renormalization-scout/tape-1776592.bits.gz
reviews/renormalization-scout/tape-2815420.bits.gz
reviews/renormalization-scout/tape-3000000.bits.gz
""".split()

WORKSPACE_FILES = """
696-campaign-2026-11-28T0015/C/left_edge.py
696-campaign-2026-11-28T0426/steady_trip.cpp
696-campaign-2026-11-28T0426/lineage.inc
696-campaign-2026-11-28T0426/replay-six.txt
696-campaign-2026-11-28T0630/source-census.tsv
696-campaign-2026-11-28T0710/track.cpp
696-campaign-2026-11-28T0710/replay-old.tsv
696-campaign-2026-11-28T0710/replay-handoffs.tsv
""".split()

REPOSITORY_FILES = """
LICENSE
restart-note/README.md
restart-note/main.tex
restart-note/note.pdf
restart-note/numbers.tex
restart-note/reproduce.py
restart-note/check_lean.py
""".split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def collect(workspace, band):
    paths = [f"{STAGE}/{path}" for path in STAGE_FILES] + WORKSPACE_FILES
    files = {path: (workspace / path).read_bytes() for path in paths}
    files.update({path: (HERE.parent / path).read_bytes() for path in REPOSITORY_FILES})
    files["data/band.tsv"] = band.read_bytes()
    return files


def write_zip(archive, files):
    members = dict(files)
    members[MANIFEST] = "".join(f"{digest(contents)}  {name}\n"
                                for name, contents in sorted(files.items())).encode("ascii")
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as out:
        for name, contents in sorted(members.items()):
            entry = ZipInfo(name, date_time=(2026, 12, 1, 0, 0, 0))
            entry.external_attr = 0o100644 << 16
            out.writestr(entry, contents, compress_type=ZIP_DEFLATED, compresslevel=9)


def validate(archive):
    errors = []
    with ZipFile(archive) as z:
        names = z.namelist()
        if len(set(names)) != len(names) or any(
            "\\" in name or ":" in name or PurePosixPath(name).is_absolute() or
            ".." in PurePosixPath(name).parts for name in names
        ):
            raise ValueError("Unsafe or duplicate ZIP member path")
        if sum(m.file_size for m in z.infolist()) > LIMIT or archive.stat().st_size > LIMIT:
            raise ValueError("Evidence exceeds the size budget.")
        manifest = {}
        for line in z.read(MANIFEST).decode("ascii").splitlines():
            checksum, name = line.split("  ", 1)
            if not re.fullmatch("[0-9a-f]{64}", checksum) or name in manifest:
                raise ValueError("Malformed manifest")
            manifest[name] = checksum
        if set(manifest) != set(names) - {MANIFEST}:
            raise ValueError("Manifest member set differs from ZIP")
        for name in names:
            content = z.read(name)
            public_text("member name", name, errors)
            if name != MANIFEST and digest(content) != manifest[name]:
                errors.append(f"Digest mismatch: {name}")
            if name == "restart-note/note.pdf":
                if content != (HERE / "note.pdf").read_bytes():
                    errors.append("The archived PDF differs from the checked repository copy.")
            elif name == f"{STAGE}/codex/reverse-witness.bin":
                if set(content) != {0, 1}:
                    errors.append("The binary witness must have one byte per tape bit.")
            elif name.endswith(".bits.gz"):
                if not re.fullmatch(rb"[01]+\n", gzip.decompress(content)):
                    errors.append(f"Unexpected snapshot encoding: {name}")
            else:
                public_text(name, content.decode("utf-8"), errors)
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"ZIP: {len(manifest)} member digests verified, zero forbidden text matches.")
    print(f"Archive: {archive.stat().st_size} bytes; SHA-256 {digest(archive.read_bytes())}")
    return manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--workspace", type=Path, help="read original evidence from this workspace")
    parser.add_argument("--band", type=Path, help="archived band lookup table for the cohort generator")
    parser.add_argument("--extract", type=Path, help="extract verified members to an empty directory")
    args = parser.parse_args()
    if bool(args.workspace) != bool(args.band):
        parser.error("--workspace and --band must be supplied together")
    if args.workspace:
        write_zip(args.archive, collect(args.workspace, args.band))
    manifest = validate(args.archive)
    if args.extract:
        args.extract.mkdir(parents=True, exist_ok=True)
        if any(args.extract.iterdir()):
            parser.error("--extract requires an empty directory")
        with ZipFile(args.archive) as archive:
            archive.extractall(args.extract)
    print(f"Lean sources in archive: {sum(name.endswith('.lean') for name in manifest)}")


if __name__ == "__main__":
    main()
