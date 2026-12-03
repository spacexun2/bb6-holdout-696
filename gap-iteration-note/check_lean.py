"""Rebuild the exact hole-gap theorem against the pinned #696 Lean base."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
BASE = "009aae7f5a47b15c1b4020c433683840544fd27b"
LEAN_COMMIT = "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b"
BASE_IMPORTS = {"AnchorInterface", "TapeEquiv", "TapeShape", "TripTransducer"}
MODULES = (
    "gap-iteration-g8/GapCosts.lean",
    "gap-kernel-g9/parser/GapParser.lean",
    "gap-kernel-g9/marker/FrontierMarker.lean",
    *(f"gap-kernel-g9/{name}.lean" for name in (
        "GapEncoding", "GapGeometry", "GapMachine", "GapEmit", "GapOrbit",
        "GapEquivalence", "GapRepresentation", "GapChronoBounds", "GapPrefix",
        "GapFrontier", "GapBudget",
    )),
)
EXECUTABLE = "gap-kernel-g9/RunControls.lean"
CONTROL_INPUTS = (
    "gap-iteration-g8/REAL-CONTROLS.tsv",
    "reverse-g6/seeds/reset-032.bits",
    "reverse-g6/seeds/reset-032-flip204.bits",
)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b")
PRINT = re.compile(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
TARGETS = {
    "Holdout696.GapIteration.blank_raw_halt_at_iff_gap_budget",
    "Holdout696.GapIteration.blank_raw_halt_iff_gap_budget",
}


def lean_code(source):
    """Strip strings and comments while preserving newlines and token boundaries."""
    result = []
    index = 0
    while index < len(source):
        if source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end == -1 else end
        elif source.startswith("/-", index):
            start = index
            depth, index = 1, index + 2
            while depth and index < len(source):
                if source.startswith(("/-", "-/"), index):
                    depth += 1 if source.startswith("/-", index) else -1
                    index += 2
                else:
                    index += 1
            if depth:
                raise ValueError("Unclosed Lean block comment")
            result.append(" " + "\n" * source.count("\n", start, index))
        elif source[index] == '"' and (index == 0 or source[index - 1] != "'"):
            index += 1
            while index < len(source) and source[index] != '"':
                index += 2 if source[index] == "\\" else 1
            index += 1
            result.append(" ")
        else:
            result.append(source[index])
            index += 1
    return "".join(result)


def checked(command, cwd, env, timeout=600):
    proc = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                          encoding="utf-8", timeout=timeout)
    if proc.returncode or proc.stderr:
        raise ValueError(f"{Path(command[0]).name} failed:\n{proc.stdout}{proc.stderr}")
    return proc.stdout


def control_rows(data):
    rows = []
    for line in data.splitlines():
        label, fields = line.split("\t", 1)
        rows.append((label.replace("\\", "/").rsplit("/", 1)[-1], fields))
    return rows


def check(executable, checker, prefix, evidence, base, build, controls):
    for name in BASE_IMPORTS:
        if not (base / f"{name}.olean").is_file():
            raise ValueError(f"Missing base module {name}.olean. Use the build from {BASE}.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (build, base))))
    env.pop("LEAN_SRC_PATH", None)
    checker_env = dict(env, LEAN_SYSROOT=prefix)
    version = checked([executable, "--version"], build, env).strip()
    if "version 4.34.0," not in version or LEAN_COMMIT not in version:
        raise ValueError(f"Unexpected Lean version: {version}")
    print(version, flush=True)
    print(f"Expected base source revision: {BASE}", flush=True)
    available = set(BASE_IMPORTS)
    statements = set()
    for relative in MODULES + (EXECUTABLE,):
        original = evidence / relative
        module = original.stem
        source = lean_code(original.read_text(encoding="utf-8"))
        if match := FORBIDDEN.search(source):
            raise ValueError(f"Forbidden Lean token {match[0]} in {relative}")
        imports = set(re.findall(r"(?m)^\s*import\s+([\w.]+)", source))
        if imports - available:
            raise ValueError(f"Unexpected imports in {relative}: {sorted(imports - available)}")
        # Keep the working directory free of pre-existing .olean files and use only declared roots.
        local = build / original.name
        shutil.copyfile(original, local)
        output = checked([executable, "--trust=0", "-j", "1", "--tstack=262144", "-o",
                          f"{module}.olean", local.name], build, env)
        for line in output.splitlines():
            if match := PRINT.fullmatch(line):
                theorem, axioms = match.groups()
                deps = {x.strip() for x in (axioms or "").split(",") if x.strip()}
                if deps - STANDARD:
                    raise ValueError(f"Nonstandard dependencies in {relative}: {line}")
                statements.add(theorem)
                print(line, flush=True)
            elif line.strip():
                raise ValueError(f"Unexpected Lean output from {relative}: {line}")
        checked([checker, "-v", module], build, checker_env)
        available.add(module)
        print(f"Kernel replay: {relative}", flush=True)
    if TARGETS - statements:
        raise ValueError(f"Missing expected theorem audits: {sorted(TARGETS - statements)}")
    print(f"Kernel and axiom audit passed: {len(MODULES)} proof modules, "
          f"one control module, {len(statements)} printed statements.")
    if controls:
        received = checked([executable, "--trust=0", "--run", str(build / "RunControls.lean"),
                            *CONTROL_INPUTS], evidence, env)
        expected = (evidence / "gap-kernel-g9/CONTROLS.tsv").read_text(encoding="utf-8-sig")
        if control_rows(received) != control_rows(expected):
            raise ValueError("The Lean executable differs from the archived control transcript.")
        print(f"Lean executable matched {len(received.splitlines())} archived control rows.")


def build_base(repo, work, executable, jobs):
    """Build the archived pinned tree without reading changes in the worktree."""
    archive = work / "base.zip"
    source = work / "base-source"
    output = work / "base-olean"
    subprocess.run(["git", "-C", str(repo), "archive", "--format=zip",
                    f"--output={archive}", BASE], check=True)
    with ZipFile(archive) as snapshot:
        snapshot.extractall(source)
    subprocess.run([sys.executable, "-B", str(source / "build.py"),
                    "--lean", executable, "--jobs", str(jobs),
                    "--output", str(output)], cwd=source, check=True)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory containing the extracted evidence/ tree")
    base = parser.add_mutually_exclusive_group(required=True)
    base.add_argument("--base-repo", type=Path, help=f"Git repository containing revision {BASE}")
    base.add_argument("--lean-path", type=Path, help=f"trusted .olean directory built from revision {BASE}")
    parser.add_argument("--jobs", type=int, default=2, help="number of concurrent processes for a cold base build")
    parser.add_argument("--lean", default="lean", help="Lean 4.34.0 executable")
    parser.add_argument("--leanchecker", help="kernel replay executable, default next to Lean")
    parser.add_argument("--controls", action="store_true", help="also rerun the archived executable controls")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    executable = shutil.which(args.lean)
    if not executable:
        parser.error("Lean executable is unavailable")
    executable = str(Path(executable).resolve())
    evidence = (args.bundle / "evidence").resolve()
    try:
        prefix = checked([executable, "--print-prefix"], HERE, os.environ).strip()
        if args.leanchecker:
            checker = shutil.which(args.leanchecker)
        else:
            checker = shutil.which(str(Path(prefix) / "bin" / ("leanchecker" + Path(executable).suffix)))
        if not checker:
            parser.error("leanchecker is unavailable")
        with tempfile.TemporaryDirectory(prefix="gap-lean-") as folder:
            work = Path(folder)
            build = work / "gap-olean"
            build.mkdir()
            if args.base_repo:
                base = build_base(args.base_repo.resolve(), work, executable, args.jobs)
            else:
                base = args.lean_path.resolve()
            check(executable, str(Path(checker).resolve()), prefix, evidence, base, build, args.controls)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"Kernel verification failed: {error}\n")


if __name__ == "__main__":
    main()
