"""Recheck the finite near-left 41 evidence from an extracted companion archive.

From the archive root, use:
    python -B gap-iteration-note/check_near_left.py evidence
    python -B gap-iteration-note/check_near_left.py evidence --graph

The default runs the exception checkers. --graph also regenerates both literal
graphs with Node.js and reruns the original width-21 Python calculation.
State rows are compared individually, and edge counts in aggregate. The
archived reviews, mathematical induction, and partial Lean receipts are
source references. This command does no Lean build or long blank-tape replay.
The synthetic controls have unproved blank reachability.

The separate guards.mjs calculation and its receipt are included for reference.
"""

import argparse
import ast
from collections import Counter
from contextlib import redirect_stdout
import csv
from functools import cache
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys
from types import ModuleType


HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "NEAR-LEFT-ARTIFACTS.tsv"
INDEPENDENT = "wall-origin-2026-12-02/independent"
RENEWAL = "wall-origin-2026-12-02/left"
LOW = "low-wall-exits-2026-12-02/main"
EXCEPTION = "low-wall-exits-2026-12-02/exception"
FOLD = "tape-language-2026-12-02/left"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def json_file(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def tsv_rows(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def verify_manifest(evidence):
    rows = tsv_rows(MANIFEST)
    require(bool(rows), "Empty near-left manifest")
    names = set()
    total = 0
    for row in rows:
        name = row["archive_member"]
        path = PurePosixPath(name)
        require(path.parts[:2] == ("evidence", "related")
                and len(path.parts) > 2
                and re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)+", name)
                and all(part not in {".", ".."} for part in name.split("/"))
                and name not in names, "Unexpected near-left archive path")
        body = evidence.joinpath(*path.parts[1:]).read_bytes()
        require(len(body) == int(row["bytes"]) and sha256(body).hexdigest() == row["sha256"],
                f"Near-left evidence digest or length mismatch: {name}")
        names.add(name)
        total += len(body)
    print(f"Verified {len(rows)} near-left member digests ({total:,} bytes).", flush=True)


def load_definitions(name, path, names, globals_=None):
    """Load named definitions without running unrelated eager imports or CLIs.

    The upstream files are hash-checked whole. This avoids importing the
    external seeded left-window experiment and unrelated saved orbit inputs.
    No selected definition body is rewritten.
    """
    tree = ast.parse(path.read_bytes(), filename=str(path))
    nodes = []
    found = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            defined = {node.name}
        elif isinstance(node, ast.Assign):
            defined = {target.id for target in node.targets if isinstance(target, ast.Name)}
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            defined = {item.asname or item.name for item in node.names}
        else:
            continue
        if defined & names:
            require(defined <= names, f"Unexpected mixed declaration in {path.name}")
            nodes.append(node)
            found.update(defined)
    require(found == names, f"Missing selected definitions in {path.name}: {names - found}")
    module = ModuleType(name)
    module.__file__ = str(path)
    module.__dict__.update(globals_ or {})
    sys.modules[name] = module
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), "exec"), vars(module))
    return module


def setup_python(related):
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(related / p) for p in (RENEWAL, LOW, "low-wall-induction-2026-12-02",
                                               "fatal-origin-2026-12-02", FOLD)]
    left = load_definitions("reverse_contacts", related / "reverse_contacts.py",
                            {"wall", "mul", "divide", "trailing", "tick", "interval", "inverse_tick"})
    load_definitions("collar_landing", related / "joint-guard/collar_landing.py",
                     {"Counter", "run_prefix", "enumerate_strip"},
                     {"tick": left.tick, "trailing": left.trailing})
    load_definitions("probe", related / "fatal-origin-2026-12-02/probe.py",
                     {"dataclass", "product", "TABLE", "RULES", "bits", "contact", "Write", "Machine"})


def python_output(path, *args):
    saved = sys.argv
    out = StringIO()
    try:
        sys.argv = [str(path), *args]
        with redirect_stdout(out):
            runpy.run_path(str(path), run_name="__main__")
    finally:
        sys.argv = saved
    return out.getvalue()


def check_json(related, directory, script, receipt, *args):
    actual = json.loads(python_output(related / directory / script, *args))
    require(actual == json_file(related / directory / receipt), f"{script} differs from {receipt}")
    return actual


def check_hidden_landings(related):
    """Recompute the exceptional-terminal rows using the original floor helpers."""
    from collar import paint, scan
    from explore import geometry, image_summary, retained, wall

    audit = load_definitions("_near_left_landing", related / EXCEPTION / "audit.py",
                             {"WINDOW", "key", "next_hole_class", "at_least_in_lane",
                              "hidden_exception_floors"},
                             {"image_summary": image_summary, "scan": scan, "paint": paint, "cache": cache})
    original = tsv_rows(related / "low-wall-induction-2026-12-02/invariant.tsv")
    target = related / EXCEPTION / "exceptional-terminal.tsv"
    with target.open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream, delimiter="\t")
        next(reader)
        saved = Counter(tuple(row) for row in reader)
    rebuilt = Counter()
    for row in original:
        left = int(row["left_word"], 16), int(row["first_hole"])
        prefix, spacing = row["right_prefix"], int(row["spacing"])
        shape = geometry(left, spacing)
        if shape is None:
            continue
        walls, end, _ = shape
        known = retained(prefix, spacing)
        _, landings = image_summary(known, 15, len(walls))
        for landing in landings:
            kind, delta = audit.next_hole_class(landing)
            if kind == "same_lane":
                continue
            offlane, merge = audit.hidden_exception_floors(known, len(walls))
            fields = (*audit.key(left, prefix, spacing), wall(left),
                      *audit.key(end, landing, 0)[:3], wall(end), kind, delta, offlane, merge)
            rebuilt[tuple("" if value is None else str(value) for value in fields)] += 1
    require(rebuilt == saved and rebuilt.total() == 1627, "Hidden landing table mismatch")
    print("Pre-spacing hidden landing table: 1,627 source/landing incidences reproduced.", flush=True)


def check_exceptions(related):
    deletion = check_json(related, LOW, "deletion.py", "CHECK.json")
    deeper = check_json(related, LOW, "deeper_deletion.py", "DEEPER.json")
    projections = check_json(related, FOLD, "projections.py", "PROJECTIONS.json")
    check_json(related, FOLD, "origins.py", "ORIGINS.json")
    print(f"Packed deletion: {len(deletion['incoming']['prefixes'])} prefixes, "
          f"{projections['deletion_projections']} width-21 projections, "
          f"{deeper['low'][2]['counts']['matching_geometries']} compatible cases through 42.", flush=True)
    check_hidden_landings(related)
    check_json(related, LOW, "merge.py", "MERGE.json")
    check_json(related, RENEWAL, "renewal.py", "RENEWAL.json")
    check_json(related, RENEWAL, "roots.py", "ROOTS.json", "--include-deletion")
    check_json(related, RENEWAL, "tight_exact.py", "TIGHT-EXACT.json")
    check_json(related, RENEWAL, "fold_renewal.py", "FOLD-RENEWAL.json")
    check_json(related, RENEWAL, "verify_fold.py", "FOLD-CHECK.json")
    check_json(related, RENEWAL, "verify_paint.py", "PAINT-CHECK.json")
    fold = check_json(related, FOLD, "fold_exit.py", "FOLD-EXIT.json")
    rejected = sum(row[-1] for row in fold["rejected"])
    require(rejected == 37 and not fold["admitted"] and not fold["zero_tail_near_fatal"],
            "Unexpected bounded inverse-fold verdict")
    print("Gap two: root and renewal checks match; all 37 inverse-fold predecessors rejected.",
          flush=True)
    review = related / "tape-language-2026-12-02/review-left/check.py"
    print(python_output(review).strip(), flush=True)
    controls = related / "leading-cuts-2026-12-02/exceptions"
    require(python_output(controls / "probe_motifs.py").strip()
            == (controls / "PROBE.log").read_text(encoding="utf-8-sig").strip(),
            "Exceptional-interface synthetic controls differ from receipt")
    print("Both exceptional-interface synthetic controls reproduced.", flush=True)


def node_json(directory, *args):
    result = subprocess.run(["node", "--max-old-space-size=1200", *args], cwd=directory,
                            check=True, timeout=180, capture_output=True, text=True, encoding="utf-8")
    return json.loads(result.stdout)


def check_graph(related):
    path = related / INDEPENDENT
    for width, cutoff, precise, log in ((15, 34, "false", "baseline34.log"),
                                         (21, 41, "true", "W21.log")):
        rebuilt = node_json(path, "--input-type=module", "-e",
                            "import {run} from './reconstruct.mjs'; "
                            f"console.log(JSON.stringify(run({{W:{width},C:{cutoff},"
                            f"high:34,precise:{precise},write:false}})));")
        saved = json_file(path / log)
        rebuilt.pop("peakRssBytes")
        saved.pop("peakRssBytes")
        require(rebuilt == saved, f"Literal graph W{width} differs from its receipt")
        table = path / f"states-c{cutoff}-w{width}-h34.tsv"
        require(rebuilt["stateSha256"] == sha256(table.read_bytes()).hexdigest(),
                f"Literal graph W{width} state rows differ")
        print(f"Literal width {width}: {rebuilt['states']:,} state rows, {rebuilt['edges']:,} edges, "
              "zero near faults.", flush=True)
    check_json(related, INDEPENDENT, "compare.py", "compare.log")
    print("Original width-21 state set, aggregate edge count and refined frontier counts agree.",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path, help="extracted evidence directory")
    parser.add_argument("--graph", action="store_true", help="also rebuild and compare graphs with Node.js")
    args = parser.parse_args()
    try:
        require(__debug__, "Run Python without optimization so the archived assertions execute")
        evidence = args.evidence.resolve()
        verify_manifest(evidence)
        related = evidence / "related"
        setup_python(related)
        check_exceptions(related)
        if args.graph:
            check_graph(related)
    except (AssertionError, OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Near-left verification failed: {error}\n")


if __name__ == "__main__":
    main()
