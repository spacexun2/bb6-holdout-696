"""Check the supplemental Lean sources without building the main paper."""

import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^]]*)\]$")


def check_group(lean, group, output, adic):
    env = os.environ.copy()
    output.mkdir()
    imports_path = [str(output)]
    if group.name == "121010":
        imports_path.append(str(adic))
    env["LEAN_PATH"] = os.pathsep.join(imports_path)
    waiting = {p.stem: p for p in sorted(group.glob("*.lean"))}
    while waiting:
        for name, path in list(waiting.items()):
            source = path.read_text(encoding="utf-8")
            imports = set(re.findall(r"(?m)^import ([\w.]+)", source))
            if imports.intersection(waiting):
                continue
            if re.search(r"(?m)^\s*axiom\s|\b(sorry|admit|native_decide)\b", source):
                raise SystemExit(f"Unexpected proof command in {path.name}")
            print(f"[{group.name}/{path.name}]", flush=True)
            result = subprocess.run([lean, "-o", str(output/f"{name}.olean"), path.name],
                                    cwd=group, env=env, timeout=900,
                                    encoding="utf-8", capture_output=True)
            print(result.stdout, end="")
            print(result.stderr, end="")
            result.check_returncode()
            for line in result.stdout.splitlines():
                if line.startswith("'") and "depends on axioms:" in line:
                    match=AXIOMS.fullmatch(line)
                    if not match or set(match[2].split(", "))-ALLOWED:
                        raise SystemExit(f"Unexpected axiom list: {line}")
            waiting.pop(name)
            break
        else:
            raise SystemExit(f"Cyclic supplemental imports in {group.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.34.0 executable")
    parser.add_argument("--scratch", type=Path, help="parent directory for a temporary build")
    parser.add_argument("--adic", type=Path, help="directory with the pinned external Adic.Basic.olean")
    args = parser.parse_args()
    subprocess.run([args.lean, "--version"], check=True)
    with TemporaryDirectory(dir=args.scratch) as scratch:
        for group in sorted((HERE/"lean").iterdir()):
            if group.name == "121010" and args.adic is None:
                print("Skipping the checkpoint interface. Supply the external Adic.Basic with --adic.")
                continue
            check_group(args.lean,group,Path(scratch)/group.name,
                        args.adic.resolve() if args.adic else None)


if __name__ == "__main__":
    main()
