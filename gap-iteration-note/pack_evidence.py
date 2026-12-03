"""Prepare the #696 evidence index, or build and verify its companion archive."""

import argparse
import csv
import gzip
import hashlib
from io import BytesIO
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from check_lean import BASE, CONTROL_INPUTS, EXECUTABLE, MODULES
import check_exterior


HERE = Path(__file__).resolve().parent
NOTE = "gap-iteration-note"
ZIP_NAME = "bb6-696-gap-iteration-evidence.zip"
LIMIT = 300_000_000
MANIFEST = "MANIFEST.sha256"
HOST = re.compile("|".join((r"(?<![\w])[A-Z]:[/\\]", r"/(?:home|Users)/[^/\s]+/",
                            "Codex-" + "(?:Workspaces|Caches)", r"\bad" + r"min\b")), re.I)
EMAIL = re.compile(r"(?<![\w.+-])[\w.+-]{1,64}@[\w.-]{1,253}\.[A-Za-z]{2,}")
HAN = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff\U00020000-\U000323af]")
CHECKPOINT = "proof/frozen-replay/FINAL"
OMISSION = "evidence/proof/frozen-replay/OMITTED-CHECKPOINT.json"

# Allowlist of local project artifacts. Proof and data files retain their stage paths.
EVIDENCE = """
N1-COLD-LEAN.log G4.md G5.md G7.md proof/STATEMENT.md proof/PROOF.md proof/OPEN.md proof/DEPENDENCIES.md
proof/independent-g5/REVIEW.md proof/independent-g6/REVIEW.md
proof/REPRODUCE.md
proof/frozen-replay/FINAL.json proof/frozen-replay/FINAL.log
proof/frozen-replay/freeze.py
gap-iteration-g8/PROOF.md gap-iteration-g8/REVIEW.md gap-iteration-g8/gap.py
gap-iteration-g8/check.py gap-iteration-g8/controls.cpp
gap-kernel-g9/RESULT.md gap-kernel-g9/AUDIT.md gap-kernel-g9/CONTROLS.tsv gap-kernel-g9/CONTROLS.log
gap-kernel-g9/compare_controls.py gap-kernel-g9/BUILD.log gap-kernel-g9/parser/REPORT.md
join-kernel/HaltJoin.lean
regime/REGIME.md regime/BRIDGE.md regime/INDEPENDENT-AUDIT.md regime/SECOND-REVIEW.md
regime/chronology-g5-audit/REVIEW.md regime/raw-visit-hook/SeamJoin.lean
regime/closure-g6/ClosureJoin.lean regime/real-prefix-g5/RESULT.md
regime/real-prefix-g5/RealPrefixWitness.lean
schedule/CUT-TO-DELETION.md schedule/NEIGHBOR-PREFIX.md schedule/NEIGHBOR-CLIP-AUDIT.md
schedule/NEIGHBOR-CLIP-CLASSIFICATION.md schedule/SINGLE-RESET-OBSTRUCTION.md
schedule/visible_neighbor.py schedule/visible/check.py schedule/visible/RESULT.md
schedule/boundary-audit/REPORT.md schedule/boundary-audit/check.py schedule/boundary-audit/check_idea.py
schedule/phase-census/COUNTS.tsv
schedule/phase-census/DEFICITS.tsv schedule/phase-census/PHASE-PASS.tsv
schedule/depth-g5/BINS.tsv schedule/depth-g5/BIN-WITNESSES.tsv schedule/far-budget/BINS.tsv
schedule/far-budget/FIRST-FALSIFIERS.tsv schedule/far-budget/PERIODS.tsv
schedule/rank-calibration-g5/RESULTS.md schedule/rank-calibration-g5/SURVIVAL.tsv
schedule/rank-calibration-g5/SURVIVAL-POOLED.tsv schedule/rank-calibration-g5/NEAR-MATCH.tsv
schedule/exterior-census/vector_engine.inc
reverse-g6/RESULT.md reverse-g6/reverse.cpp reverse-g6/contrast.py reverse-g6/verify.py
reverse-g6/seeds/MANIFEST.tsv reverse-g6/CONTRAST.log
reverse-g6/runs-final-short/SUMMARY.tsv reverse-g6/runs-final-long/SUMMARY.tsv
reverse-g6/runs-final-short/reset-032/events.tsv reverse-g6/runs-final-short/reset-032/summary.tsv
reverse-g6/runs-final-long/reset-032-flip204/events.tsv reverse-g6/runs-final-long/reset-032-flip204/summary.tsv
reverse-g6/runs-final-long/reset-032-flip204/final.tape
near-miss-g8/RESULT.md near-miss-g8/census.cpp near-miss-g8/verify.cpp near-miss-g8/summarize.py
near-miss-g8/FROZEN-LITERAL.log near-miss-g8/FROZEN-SUMMARY.log
near-miss-g8/PackedClip.lean near-miss-g8/KERNEL.log
near-miss-g8/frozen/CHECKPOINTS.tsv near-miss-g8/frozen/SINGLETON.tsv near-miss-g8/frozen/DISTRIBUTIONS.tsv
structure-g6/GEOMETRY-SUMMARY.tsv structure-g6/GEOMETRY-RAW-TERMINALS.tsv structure-g6/GEOMETRY.tsv
structure-g6/SNAPSHOTS.tsv structure-g6/VERIFIED-ENDPOINTS.tsv structure-g6/TRAFFIC-TOTAL.tsv
structure-g6/TRIP-TOTAL.tsv structure-g6/TRAFFIC-BY-RECORD-DEPTH.tsv structure-g6/TRAFFIC-BY-DEPTH.tsv
structure-g6/PROPORTIONALITY-FIT.tsv structure-g6/PROPORTIONALITY.tsv
structure-g6/INPUT-SHA256.tsv structure-g6/EVIDENCE-SHA256.tsv
structure-g6/geometry.py structure-g6/traffic.cpp structure-g6/vector-blocks.inc structure-g6/summarize.py
calibration-g6/DESIGN.md calibration-g6/RESULT.md calibration-g6/calibrate.py
calibration-g6/MODEL.json calibration-g6/SCORING.json calibration-g6/PERIODS.tsv
calibration-g6/SCORE.tsv calibration-g6/PREFIX-FORECAST.tsv calibration-g6/NEXT-FORECAST.tsv
calibration-g6/NEXT-FREEZE.json calibration-g6/SCENARIO.tsv
event-clock-g6/clock.cpp event-clock-g6/METHOD.md event-clock-g6/RECENT-30-COMPARABLE-PAIRS.tsv
event-clock-g6/t1.pairs.tsv event-clock-g6/FIRST-PAIR-TRACE.tsv event-clock-g6/FIRST-PAIR-BIRTH.tsv
event-clock-audit-g6/FIRST-DIFFERENCES.tsv event-clock-audit-g6/RESULT.md
shield-g7/ARRIVALS.tsv shield-g7/check.py traveling-edge-g5/audit_edge.py
traveling-wave/p1-boundaries.tsv traveling-wave/p2-period-compare.tsv traveling-wave/METHOD.md
joint-rank-g6/RESULT.md joint-rank-g6/RANK.tsv
time-kernel/RESULT.md time-kernel/KERNEL.tsv
lazy-g8/evidence/late/next-3/TIMINGS.tsv lazy-g8/evidence/late/old-2/TIMINGS.tsv
crossing-g9/RESULT.md crossing-g9/COUNTS-AND-WITNESSES.json crossing-g9/CONTROL-ROWS.tsv
crossing-g9/CLOSURE.tsv crossing-g9/SPATIAL.tsv crossing-g9/probe.py crossing-g9/closure.cpp
replay/replay.cpp replay/engine.inc
left41-g9/AUDIT.log left41-g9/Gap26Gap11Alt.lean left41-g6/AUDIT.log left41-g8/AUDIT.log
left41-gap25-g5/AUDIT.log left41-gap25-next/AUDIT.log
left41-g8/Gap26Gap11.lean left41-g6/Gap26Grouped.lean left41-next/Gap26Renewal.lean
left41-gap25-g5/Gap25Grouped.lean left41-gap25-next/Gap25Gap14.lean
""".split()
RELATED = """
tape-language-2026-12-02/left/REPORT.md
tape-language-2026-12-02/review-left/REPORT.md
residue-2026-12-02/kernel41/REPORT.md
""".split()

# Entries in the printed index cite representative files. The archive manifest hashes all files.
INDEX = (
    ("Exact blank-run halt equivalence", "Lean kernel", "gap-kernel-g9/GapBudget.lean",
     "blank_raw_halt_at_iff_gap_budget", "blank_raw_halt_iff_gap_budget"),
    ("Earliest fresh return and fatal chronology", "Lean kernel", "gap-kernel-g9/GapFrontier.lean",
     "advance_returns_at_next_fresh", "advance_fatal_without_fresh"),
    ("Fatal-position partition", "Lean kernel", "join-kernel/HaltJoin.lean", "blank_halt_partition"),
    ("Conditional seam progress", "Lean kernel", "regime/closure-g6/ClosureJoin.lean",
     "no_halt_of_no_protected_fold", "unbounded_right_of_no_protected_fold"),
    ("First-deletion reduction and exterior producer", "Reviewed written proof and finite checks",
     "proof/PROOF.md"),
    ("Open raw-to-Lean obligations", "Written dependency record", "proof/OPEN.md"),
    ("Qualifying cut and deletion", "Reviewed written proof", "schedule/CUT-TO-DELETION.md"),
    ("Visible roots and physical ancestry", "Reviewed written proof and finite checks",
     "schedule/visible/RESULT.md"),
    ("Right contacts at the moving boundary", "Independent audit and finite checks",
     "schedule/boundary-audit/REPORT.md"),
    ("Exact producer schedule", "Reviewed written proof and finite checks",
     "related/family-roots-2026-12-02/SCHEDULE.md"),
    ("Right-neighbor prefix for two nonterminal contacts", "Reviewed written proof and finite checks",
     "schedule/NEIGHBOR-CLIP-AUDIT.md"),
    ("Packed clipping and retreat identities", "Lean kernel",
     "near-miss-g8/PackedClip.lean", "singleton_after_clip_iff_packed",
     "retreat_eq_trailing_run"),
    ("Near-left exceptions and partial transfer", "Written proof and finite checks; partial Lean coverage",
     "left41-g9/AUDIT.log"),
    ("Near-left written composition", "Written proof and finite checks",
     "related/tape-language-2026-12-02/left/REPORT.md"),
    ("Near-left graph reconstruction", "Independent implementation and finite checks",
     "related/wall-origin-2026-12-02/independent/REPORT.md"),
    ("Reverse-implication controls", "Finite computation", "reverse-g6/RESULT.md"),
    ("Halted splices in abstract crossing graphs", "Finite computation",
     "crossing-g9/COUNTS-AND-WITNESSES.json"),
    ("Aligned folds and singleton census", "Finite computation", "near-miss-g8/frozen/CHECKPOINTS.tsv"),
    ("Frozen geometry and seam traffic", "Finite computation", "structure-g6/TRAFFIC-BY-RECORD-DEPTH.tsv"),
    ("Held-out prefix calibration", "Finite computation", "calibration-g6/SCORE.tsv"),
    ("Final replay counters and snapshot commitment", "Finite computation", CHECKPOINT + ".json"),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked_text(label, text):
    for category, pattern in (("host or account", HOST), ("email", EMAIL), ("Han", HAN)):
        if match := pattern.search(text):
            line = text.count("\n", 0, match.start()) + 1
            raise ValueError(f"{label}:{line}: forbidden {category} text")


def safe_name(name):
    path = PurePosixPath(name)
    if (not re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*", name)
            or path.as_posix() != name or any(part in {".", ".."} or part.endswith(".")
                                              for part in name.split("/"))):
        raise ValueError("Unsafe archive member name")
    reserved = {"CON", "PRN", "AUX", "NUL", *(f"{root}{i}" for root in ("COM", "LPT") for i in range(10))}
    if any(part.split(".", 1)[0].upper() in reserved for part in path.parts):
        raise ValueError("Reserved archive member name")
    checked_text("member name", name)


def pdf_text(label, data):
    from pypdf import PdfReader

    document = PdfReader(BytesIO(data), strict=True)
    if not document.pages or document.is_encrypted:
        raise ValueError(f"Unreadable PDF: {label}")
    checked_text(f"{label} metadata", str(document.metadata))
    if document.xmp_metadata:
        checked_text(f"{label} XMP", document.xmp_metadata.stream.get_data().decode("utf-8"))
    for i, page in enumerate(document.pages, 1):
        text = page.extract_text()
        if not text.strip():
            raise ValueError(f"No extractable text on {label} page {i}")
        checked_text(f"{label} page {i}", text)
    return len(document.pages)


def scan_member(name, data):
    safe_name(name)
    if name.endswith(".pdf"):
        return pdf_text(name, data)
    if name.endswith(".bits.gz"):
        return 0  # The sole allowed nested gzip is jointly checked with its metadata.
    if name.endswith(".bits"):
        tape_header(data)
    else:
        checked_text(name, data.decode("ascii" if name.endswith((".tex", ".bib")) else "utf-8-sig"))
    return 0


def tape_header(raw):
    header, _, bits = raw.partition(b"\n")
    if not re.fullmatch(rb"[0-9]+[ \t]+[0-9]+[ \t]+-?[0-9]+\r?", header):
        raise ValueError("Invalid tape checkpoint header")
    trip, step, record = map(int, header.split())
    bits = bits.rstrip(b"\r\n")
    if len(bits) != trip + record + 1 or not re.fullmatch(rb"0[01]*", bits):
        raise ValueError("Invalid tape checkpoint bit word")
    return trip, step, record


def check_checkpoint(files):
    prefix = "evidence/" + CHECKPOINT
    data = json.loads(files[prefix + ".json"])
    log = files[prefix + ".log"].decode("ascii")
    if (log.split()[0] != data["utc"]
            or any(not re.search(fr"\b{key}={data[field]}\b", log)
                   for key, field in (("trip", "trip"), ("step", "step"), ("R", "record"), ("F0", "f0")))):
        raise ValueError("Frozen checkpoint log disagrees with its metadata")
    for key in ("checkpoint_sha256", "compressed_sha256"):
        if not re.fullmatch(r"[0-9a-f]{64}", data[key]):
            raise ValueError(f"Invalid frozen checkpoint hash: {key}")
    packed = files.get(prefix + ".bits.gz")
    if packed is None:
        omitted = json.loads(files[OMISSION])
        if (omitted["path"] != CHECKPOINT + ".bits.gz"
                or omitted["compressed_bytes"] < 1
                or omitted["raw_bytes"] != data["raw_bytes"]
                or omitted["compressed_sha256"] != data["compressed_sha256"]
                or omitted["checkpoint_sha256"] != data["checkpoint_sha256"]):
            raise ValueError("Invalid hash-only checkpoint record")
        return data["step"], False
    if OMISSION in files:
        raise ValueError("Archive contains both a checkpoint and an omission record")
    if not packed.startswith(b"\x1f\x8b\x08\x00"):
        raise ValueError("Expected a bare gzip stream without optional metadata")
    with gzip.GzipFile(fileobj=BytesIO(packed)) as stream:
        raw = stream.read(LIMIT + 1)
    if len(raw) > LIMIT:
        raise ValueError("Frozen checkpoint expands past the size budget")
    if (len(raw) != data["raw_bytes"] or digest(raw) != data["checkpoint_sha256"]
            or digest(packed) != data["compressed_sha256"]
            or tape_header(raw) != (data["trip"], data["step"], data["record"])):
        raise ValueError("Frozen checkpoint disagrees with its metadata")
    return data["step"], True


def collect_evidence(stage):
    paths = sorted(set(EVIDENCE) | set(MODULES) | {EXECUTABLE} | set(CONTROL_INPUTS))
    files = {f"evidence/{name}": (stage / name).read_bytes() for name in paths}
    for name in ("README.md", "check.py", "cells.json"):
        files[f"evidence/supplement/{name}"] = (HERE / "supplement" / name).read_bytes()
    for name in RELATED:
        files[f"evidence/related/{name}"] = (stage.parent / name).read_bytes()
    for row in check_exterior.inventory():
        data = check_exterior.from_sources(row, stage, HERE.parent)
        files[row["archive_member"]] = check_exterior.verified(row, data)
    with (HERE / "NEAR-LEFT-ARTIFACTS.tsv").open(encoding="ascii", newline="") as index:
        for row in csv.DictReader(index, delimiter="\t"):
            source = row["original_repo_relative"]
            safe_name(source)
            relative = PurePosixPath(source).relative_to("696-restart-2026-12-01/codex")
            member = f"evidence/related/{relative.as_posix()}"
            if row["archive_member"] != member:
                raise ValueError(f"Unexpected near-left evidence location: {member}")
            data = stage.parent.joinpath(*relative.parts).read_bytes()
            if len(data) != int(row["bytes"]) or digest(data) != row["sha256"]:
                raise ValueError(f"Near-left evidence differs: {member}")
            files[member] = data
    compressed = CHECKPOINT + ".bits.gz"
    name = "evidence/" + compressed
    files[name] = (stage / compressed).read_bytes()
    for name, content in files.items():
        scan_member(name, content)
    check_checkpoint(files)
    packed = files.pop(name)
    metadata = json.loads(files["evidence/" + CHECKPOINT + ".json"])
    omission = {"path": compressed, "compressed_bytes": len(packed),
                "raw_bytes": metadata["raw_bytes"],
                "compressed_sha256": metadata["compressed_sha256"],
                "checkpoint_sha256": metadata["checkpoint_sha256"]}
    files[OMISSION] = (json.dumps(omission, indent=2, sort_keys=True) + "\n").encode("ascii")
    return files


def evidence_index(files):
    lines = [r"% Generated by pack_evidence.py --index-only.",
             r"\begingroup\small", r"\setlength{\parskip}{0pt}",
             r"Representative archive paths are relative to \texttt{evidence/}. Each SHA-256 is shown in two halves. The archive manifest includes the full hashes, including the note source and PDF.",
             ""]
    for title, level, name, *theorems in INDEX:
        checksum = digest(files["evidence/" + name])
        lines += [r"\noindent\textbf{" + title + "}. " + level + r".\par",
                  r"\texttt{\detokenize{" + name + r"}}\par"]
        lines += [r"\texttt{\detokenize{" + theorem + r"}}\par" for theorem in theorems]
        lines += [r"\texttt{" + checksum[:32] + " " + checksum[32:] + r"}\par", ""]
    return "\n".join(lines + [r"\endgroup", ""]).encode("ascii")


def bundle_readme():
    return f"""# Evidence for the #696 hole-gap iteration note

From this extracted directory, with Python 3.11 or later:

    python -B {NOTE}/pack_evidence.py /path/to/{ZIP_NAME}
    python -B {NOTE}/audit_numbers.py evidence
    python -B {NOTE}/check_lean.py . --base-repo /path/to/base-repository --controls
    lean --trust=0 evidence/near-miss-g8/PackedClip.lean
    python -B evidence/gap-iteration-g8/check.py evidence/gap-iteration-g8/REAL-CONTROLS.tsv
    python -B {NOTE}/check_exterior.py .
    python -B {NOTE}/check_near_left.py evidence --graph

The archive verifier requires pypdf for page text and PDF metadata. The Lean
command rebuilds the prerequisite modules from Git revision {BASE}, then
rebuilds the exact gap iteration and replays it with Lean 4.34.0 and leanchecker.
Alternatively, pass --lean-path for an existing build from that revision.
The near-left graph recreation uses Node.js. Omitting --graph runs the
exception checks only.

The mixed proof, scope statement, audit and open obligations are under
evidence/proof/. Selected support from earlier stages is in evidence/related/.
The documents retain their original cross-references. Links to omitted
workspace files are provenance references. The
kernel checker covers the exact theorem and its controls. Other Lean files in
the archive are source references for the mixed proof and partial near-left
checks. Archived synthetic starts have unproved blank reachability. The short
checks read frozen observations and do not rerun the long replay. The raw and
compressed checkpoint hashes are in evidence/{CHECKPOINT}.json. The full tape
is omitted. Its length and hashes are in the matching omission record.
Explorer artifacts are cited in the note.
""".encode("ascii")


def collect_note(files):
    index = HERE / "evidence-index.tex"
    if index.read_bytes().replace(b"\r\n", b"\n") != evidence_index(files):
        raise ValueError("Evidence index stale. Regenerate it and rebuild the PDF before packing")
    required = {"main.tex", "note.pdf", "audit_numbers.py", "numbers.tex", "NUMBERS-AUDIT.tsv", "open-hooks.tex",
                "check_lean.py", "pack_evidence.py", "evidence-index.tex",
                "check_exterior.py", "EXTERIOR-ARTIFACTS.tsv",
                "check_near_left.py", "NEAR-LEFT-ARTIFACTS.tsv", "SCHEDULE.md"}
    optional = {"README.md", "build_note.py", "NOVELTY.md", "REVIEW.md", "REVIEW-RESPONSE.md",
                "REVIEW-RECHECK.md", "NEAR-LEFT-REVIEW.md"}
    files.update({f"{NOTE}/{name}": (HERE / name).read_bytes() for name in required | {
        name for name in optional if (HERE / name).is_file()
    }})
    files["LICENSE"] = (HERE.parent / "LICENSE").read_bytes()
    files["README.md"] = bundle_readme()


def write_zip(path, files):
    members = {**files, MANIFEST: "".join(f"{digest(content)}  {name}\n"
                                        for name, content in sorted(files.items())).encode("ascii")}
    with ZipFile(path, "w", compression=ZIP_DEFLATED, compresslevel=6) as out:
        for name, body in sorted(members.items()):
            entry = ZipInfo(name, date_time=(2026, 12, 2, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = (stat.S_IFREG | 0o644) << 16
            out.writestr(entry, body, compress_type=ZIP_DEFLATED, compresslevel=6)


def validate(path, *, compare_local_pdf=True):
    with ZipFile(path) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        if len({name.casefold() for name in names}) != len(names):
            raise ValueError("Duplicate archive member path")
        if archive.comment:
            raise ValueError("Unexpected ZIP comment")
        if path.stat().st_size > LIMIT or sum(entry.file_size for entry in entries) > LIMIT:
            raise ValueError("Evidence exceeds the size budget")
        for entry in entries:
            safe_name(entry.filename)
            file_type = stat.S_IFMT(entry.external_attr >> 16)
            if entry.is_dir() or file_type not in {0, stat.S_IFREG} or entry.extra or entry.comment:
                raise ValueError("Nonregular ZIP member")
        manifest = {}
        for line in archive.read(MANIFEST).decode("ascii").splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            if not match or match[2] in manifest:
                raise ValueError("Malformed manifest")
            manifest[match[2]] = match[1]
        if set(manifest) != set(names) - {MANIFEST}:
            raise ValueError("Manifest member set differs from ZIP")
        pdf = f"{NOTE}/note.pdf"
        gzip_files = {name for name in names if name.endswith(".gz")}
        if pdf not in manifest or OMISSION not in manifest or gzip_files:
            raise ValueError("Expected the note PDF and a hash-only checkpoint record")
        pages = 0
        frozen = {}
        for name in names:
            data = archive.read(name)
            if name != MANIFEST and digest(data) != manifest[name]:
                raise ValueError(f"Digest mismatch: {name}")
            pages += scan_member(name, data)
            if name.startswith(f"evidence/{CHECKPOINT}.") or name == OMISSION:
                frozen[name] = data
            if name == pdf and compare_local_pdf and data != (HERE / "note.pdf").read_bytes():
                raise ValueError("Archived PDF differs from the note beside the checker")
        steps, embedded = check_checkpoint(frozen)
    print(f"ZIP: {len(manifest)} member digests verified; {pages} PDF pages; zero forbidden text matches.")
    detail = "compressed and raw checkpoint hashes verified" if embedded else "metadata and hash-only record verified"
    print(f"Frozen replay: {steps:,} completed instructions; {detail}.")
    return manifest


def extract(path, destination):
    destination.mkdir(parents=True, exist_ok=True)
    if any(destination.iterdir()):
        raise ValueError("Extract into an empty directory")
    with ZipFile(path) as archive:
        archive.extractall(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", help="companion ZIP path")
    parser.add_argument("--stage", type=Path, help="frozen overnight stage directory")
    parser.add_argument("--index-only", action="store_true", help="write the TeX index before building the PDF")
    parser.add_argument("--extract", type=Path, help="extract validated evidence to an empty directory")
    args = parser.parse_args()
    if args.index_only:
        if not args.stage or args.archive or args.extract:
            parser.error("--index-only requires --stage and no archive or extraction path")
    elif not args.archive:
        parser.error("an archive path is required")
    try:
        if args.index_only:
            (HERE / "evidence-index.tex").write_bytes(evidence_index(collect_evidence(args.stage)))
            print("Evidence inputs scanned and frozen checkpoint verified; wrote evidence-index.tex.")
            return
        archive = args.archive.resolve()
        if args.stage:
            if archive.name != ZIP_NAME or archive.is_relative_to(HERE.parent):
                raise ValueError(f"Write {ZIP_NAME} outside the release checkout")
            files = collect_evidence(args.stage)
            collect_note(files)
            if sum(map(len, files.values())) > LIMIT:
                raise ValueError("Evidence exceeds the size budget before packing")
            with tempfile.TemporaryDirectory(prefix="gap-evidence-", dir=archive.parent) as directory:
                candidate = Path(directory) / ZIP_NAME
                write_zip(candidate, files)
                validate(candidate)
                candidate.replace(archive)
            (HERE / "evidence.sha256").write_bytes(f"{digest(archive.read_bytes())}  {ZIP_NAME}\n".encode("ascii"))
        else:
            validate(archive)
            if (receipt := HERE / "evidence.sha256").is_file():
                expected = receipt.read_text(encoding="ascii").split()[0]
                if digest(archive.read_bytes()) != expected:
                    raise ValueError("Archive SHA-256 disagrees with the note receipt")
        if args.extract:
            extract(archive, args.extract)
        print(f"Archive: {archive.stat().st_size:,} bytes; SHA-256 {digest(archive.read_bytes())}")
    except (ImportError, OSError, ValueError, KeyError, RuntimeError) as error:
        parser.exit(1, f"Evidence verification failed: {error}\n")


if __name__ == "__main__":
    main()
