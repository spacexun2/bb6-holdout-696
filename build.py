"""Build the BB(6) proof sources from an empty output directory."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import nullcontext
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic


ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.34.0"
EXPECTED = 93


def lean_code(source):
    """Remove strings and comments, including nested Lean block comments."""
    result = []
    at = 0
    while at < len(source):
        if source.startswith("--", at):
            end = source.find("\n", at)
            at = len(source) if end == -1 else end
        elif source.startswith("/-", at):
            depth, at = 1, at + 2
            while depth and at < len(source):
                pair = source[at:at + 2]
                if pair in ("/-", "-/"):
                    depth += 1 if pair == "/-" else -1
                    at += 2
                else:
                    result.append("\n" if source[at] == "\n" else " ")
                    at += 1
            if depth:
                raise ValueError("unclosed Lean comment")
        elif source[at] == '"':
            at += 1
            while at < len(source) and source[at] != '"':
                at += 2 if source[at] == "\\" else 1
            at += 1
            result.append(" ")
        else:
            result.append(source[at])
            at += 1
    return "".join(result)


def sources():
    modules = {}
    imports = {}
    for folder in sorted(ROOT.iterdir()):
        if not folder.is_dir() or not folder.name.startswith(("696-", "58953-recon-")):
            continue
        for path in sorted(folder.rglob("*.lean")):
            if path.stem in modules:
                raise ValueError(f"Duplicate module name: {path.stem}")
            text = lean_code(path.read_text(encoding="utf-8"))
            forbidden = re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", text)
            if forbidden:
                line = text[:forbidden.start()].count("\n") + 1
                raise ValueError(f"{path.relative_to(ROOT)}:{line}: forbidden token {forbidden[0]}")
            modules[path.stem] = path
            imports[path.stem] = set(re.findall(r"(?m)^\s*import\s+([\w.]+)", text))
    if len(modules) != EXPECTED:
        raise ValueError(f"Expected {EXPECTED} modules, found {len(modules)}")
    for name, deps in imports.items():
        unresolved = deps - modules.keys() - {"Lean", "Std"}
        if unresolved:
            raise ValueError(f"{name}: imports outside the release and standard library: {unresolved}")
        deps.intersection_update(modules)
    return modules, imports


def compile_one(command, env, output, source):
    module = source.stem
    log = output / (module + ".log")
    start = monotonic()
    with log.open("wb") as diagnostics:
        subprocess.run(
            [*command, "-j", "1", "--tstack=262144", f"--root={source.parent}",
             "-o", str(output / (module + ".olean")), str(source)],
            cwd=source.parent, env=env, stdout=diagnostics, stderr=subprocess.STDOUT, check=True)
    text = log.read_text(encoding="utf-8", errors="replace")
    if re.search(r"\b(?:sorryAx|ofReduceBool|ofReduceNat|Lean\.ofReduce)\b", text):
        raise ValueError(f"{module}: disallowed axiom in compiler output")
    print(f"{module:28} {monotonic() - start:8.2f} s", flush=True)


def build(command, jobs, output):
    modules, imports = sources()
    if output.exists() and any(output.iterdir()):
        raise ValueError("Choose an empty output directory for the cold build")
    output.mkdir(parents=True, exist_ok=True)
    # Never import a cached project module from the caller's environment.
    env = dict(os.environ, LEAN_PATH=str(output))
    version = subprocess.check_output([*command, "--version"], env=env, text=True)
    if not re.search(r"\bversion 4\.34\.0,", version):
        raise ValueError(f"Wrong Lean version: {version.strip()}")
    print(version.strip(), flush=True)
    start = monotonic()
    boot = ["RightCycle", "TripTransducer", "TapeParse", "TapeEquiv", "AnchorTripKernel", "AnchorTripData"]
    priority = {name: index for index, name in enumerate(boot)}
    remaining = set(modules)
    finished = set()
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        running = {}
        while remaining or running:
            ready = sorted((m for m in remaining if imports[m] <= finished),
                           key=lambda m: (priority.get(m, len(boot)), m))
            for name in ready[:jobs - len(running)]:
                remaining.remove(name)
                job = workers.submit(compile_one, command, env, output, modules[name])
                running[job] = name
            if not running:
                raise ValueError(f"Cyclic project imports: {sorted(remaining)}")
            ended, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in ended:
                name = running.pop(job)
                try:
                    job.result()
                except (subprocess.CalledProcessError, ValueError):
                    print((output / (name + ".log")).read_text(encoding="utf-8", errors="replace"),
                          file=sys.stderr)
                    raise
                finished.add(name)
    print(f"Compiled all {len(finished)} sources in {monotonic() - start:.2f} s. Checking axioms.", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT / "audit_build.py"), str(output), *command],
                   cwd=ROOT, env=env, check=True)
    print(f"Cold build and axiom audit: {len(finished)} sources, {monotonic() - start:.2f} s.",
          flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=2, help="concurrent Lean processes (default: 2)")
    cli.add_argument("--output", type=Path, help="keep the files in this empty directory")
    cli.add_argument("--lean", type=Path, help="direct path to Lean 4.34.0 instead of elan")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    command = [str(args.lean.resolve())] if args.lean else ["elan", "run", TOOLCHAIN, "lean"]
    target = (nullcontext(str(args.output.resolve())) if args.output
              else tempfile.TemporaryDirectory(prefix="bb6-lean-"))
    try:
        with target as folder:
            build(command, args.jobs, Path(folder))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f"Build failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
