"""Check the restart's Lean 4.34.0 sources against the pinned base build."""

import argparse
import os
from pathlib import Path
import re
import subprocess


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PRINT = re.compile(r"^'[^'\n]+' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.MULTILINE)
STAGE = "696-restart-2026-12-01"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="extracted evidence directory")
    parser.add_argument("--lean", default="lean", help="Lean 4.34.0 executable")
    parser.add_argument("--lean-path", type=Path, required=True, help="pinned base .olean directory")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.34\.0\b", version):
        parser.error(f"Expected Lean 4.34.0, found {version}")
    if not (args.lean_path / "Anchor119.olean").is_file():
        parser.error("--lean-path must contain Anchor119.olean from the base build")
    root = (args.bundle / STAGE).resolve()
    files = sorted(root.rglob("*.lean"))
    if len(files) != 10:
        raise SystemExit(f"Expected 10 Lean certificate sources, found {len(files)}.")
    env = {**os.environ, "LEAN_PATH": str(args.lean_path.resolve())}
    count = 0
    print(version, flush=True)
    for file in files:
        source = file.read_text(encoding="utf-8")
        if re.search(r"(?m)^\s*axiom\s|\b(sorry|admit|native_decide)\b", source):
            raise SystemExit(f"Unexpected proof command in {file.name}")
        proc = subprocess.run([args.lean, "--trust=0", "--tstack=262144", file.name], env=env,
                              cwd=file.parent, capture_output=True, encoding="utf-8", timeout=600)
        print(f"[{file.relative_to(root).as_posix()}]", flush=True)
        if proc.returncode or proc.stderr:
            print(proc.stdout, end="")
            print(proc.stderr, end="")
            proc.check_returncode()
            raise SystemExit("Unexpected Lean diagnostics")
        records = list(PRINT.finditer(proc.stdout))
        if not records or PRINT.sub("", proc.stdout).strip():
            raise SystemExit(f"Unexpected Lean output: {proc.stdout}")
        for record in records:
            names = {name.strip() for name in (record[1] or "").split(",") if name.strip()}
            if names - STANDARD:
                raise SystemExit(f"Unexpected axiom list: {record[0]}")
            print(" ".join(record[0].split()), flush=True)
            count += 1
    print(f"Kernel and axiom audit passed: {len(files)} files, {count} statements.")


if __name__ == "__main__":
    main()
