"""Rebuild the bundled Lean dependency closure and replay the paper's modules."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "lean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--bin-dir", type=Path, help="Lean 4.34.0 bin directory")
    parser.add_argument("--memory-mb", type=int, default=1024)
    parser.add_argument("--timeout", type=int, default=120, help="Seconds per module")
    parser.add_argument("--replay-only", action="store_true")
    args = parser.parse_args()

    def find(name):
        if args.bin_dir:
            return str(args.bin_dir.resolve() / (name + (".exe" if os.name == "nt" else "")))
        executable = shutil.which(name)
        if not executable:
            parser.error(f"{name} not found; use --bin-dir")
        return executable

    lean, checker = find("lean"), find("leanchecker")
    output = args.output.resolve()
    order = (SOURCES / "BUILD-ORDER.txt").read_text(encoding="ascii").splitlines()
    if not args.replay_only and output.exists() and any(output.iterdir()):
        parser.error("--output must be empty for a rebuild")
    output.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": str(output)}
    options = dict(env=env, cwd=ROOT, check=True, timeout=args.timeout)
    version = subprocess.check_output([lean, "--version"], **options, text=True)
    if "version 4.34.0," not in version:
        parser.error(f"Expected Lean 4.34.0, got {version.strip()}")
    print(version.strip(), flush=True)

    if not args.replay_only:
        for name in order:
            print(f"Building {name}", flush=True)
            subprocess.run(
                [lean, "--trust=0", "-j", "1", "-M", str(args.memory_mb),
                 f"--root={SOURCES}", "-o", str(output / f"{name}.olean"),
                 str(SOURCES / f"{name}.lean")],
                **options,
            )
    for name in order:
        if name.startswith(("Producer", "RightWindow125")):
            subprocess.run([checker, "-v", name], **options)


if __name__ == "__main__":
    main()
