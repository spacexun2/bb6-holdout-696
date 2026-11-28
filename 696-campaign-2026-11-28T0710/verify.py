"""Rebuild the kernel checks and verify the recorded fifth-segment artifacts."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
MODULES = ("Indistinguishable", "SixPassInverse", "ProtectedRetreat")


def run(args, environment, timeout):
    proc = subprocess.run(args, cwd=HERE, env=environment, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--band", type=Path, required=True)
    parser.add_argument("--prior-build", action="append", type=Path)
    parser.add_argument("--simulator", type=Path, help="also rerun the 12-million-trip experiment")
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    prior = args.prior_build or []
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (build,*prior)),
               PYTHONIOENCODING="utf-8")
    elan = shutil.which("elan")
    if elan is None:
        raise SystemExit("elan is required")
    for module in MODULES:
        source = HERE / f"{module}.lean"
        assert not any(term in source.read_text(encoding="utf-8")
                       for term in ("sorry", "native_decide"))
        print(f"\n{module}", flush=True)
        output = run([elan, "run", "leanprover/lean4:v4.34.0", "lean", "-o",
                      str(build / f"{module}.olean"), str(source)], env, 180)
        assert not any(term in output for term in ("sorryAx", "native_decide.ax", "Lean.ofReduceBool",
                                                  "warning:"))
    band = str(args.band.resolve())
    for script, arguments in (
            ("counterexample.py", [band]), ("six_pass_inverse.py", []), ("finite_cohorts.py", []),
            ("summarize.py", [str(HERE / "replay"), str(build / "OLD-STOCK.md")])):
        print(f"\n{script}", flush=True)
        result = run([sys.executable, "-B", script, *arguments], env, 110)
        assert "Stopped at the declared budget" not in result
    assert (build / "OLD-STOCK.md").read_text(encoding="utf-8") == (
        HERE / "OLD-STOCK.md").read_text(encoding="utf-8")
    if args.simulator:
        prefix = build / "replay"
        output = run([str(args.simulator.resolve()), band, str(prefix), "12000000", "900"], env, 915)
        assert output == (HERE / "replay.log").read_text(encoding="ascii")
        for name in ("replay-old.tsv", "replay-handoffs.tsv"):
            # Compare line content; the recorded tables use CRLF, a Linux build writes LF.
            assert (build / name).read_bytes().replace(b"\r\n", b"\n") == (
                HERE / name).read_bytes().replace(b"\r\n", b"\n")
    print("\nFifth-segment verification passed.")


if __name__ == "__main__":
    main()
