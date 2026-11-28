"""Rebuild the third-segment Lean proofs and verify finite evidence."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

from compare_schedule import compare, compare_six


HERE = Path(__file__).resolve().parent
MODULES = (
    "Progress", "FrontierRank", "GroupOrder", "RawGroupCount", "RawFrontierMove",
    "NoBoundedRun", "JumpLaw", "Columns", "CutComposition",
)


def check(command, env, timeout):
    print(f"\n{command[-1]}", flush=True)
    result = subprocess.run(command, cwd=HERE, env=env, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
    print(result.stdout, end="", flush=True)
    for forbidden in ("sorryAx", "native_decide.ax", "Lean.ofReduceBool"):
        if forbidden in result.stdout:
            raise SystemExit(f"Unexpected proof dependency: {forbidden}")
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--second-build", type=Path, required=True)
    parser.add_argument("--first-build", type=Path, required=True)
    parser.add_argument("--simulator", type=Path, help="also rerun the independent packed simulator")
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in
                                      (build,args.second_build,args.first_build))
    env["PYTHONIOENCODING"] = "utf-8"
    elan = shutil.which("elan")
    if elan is None:
        raise SystemExit("elan is required")
    for name in MODULES:
        check([elan,"run","leanprover/lean4:v4.34.0","lean","-o",str(build/f"{name}.olean"),
               f"{name}.lean"],env,180)
    table = build/"band.tsv"
    check([sys.executable,"-B","export_band.py",str(table)],env,60)
    check([sys.executable,"-B","frontier_check.py"],env,75)
    check([sys.executable,"-B","profiles.py"],env,115)
    compare(HERE/"schedule.tsv")
    compare_six(HERE/"schedule-six.tsv")
    if args.simulator is not None:
        exe = str(args.simulator.resolve())
        check([exe,"--self-check"],env,30)
        trace = build/"schedule.tsv"
        lineages = build/"lineages.tsv"
        replay = check([exe,str(table),"3500000","480","28",str(trace),str(lineages)],env,490)
        assert "rank_zero trips=1402979 steps=1034458255009 " in replay
        assert "guarded_source trips=1776592 steps=1658474837286 " in replay
        assert "end trips=2815420 steps=4161556628850 " in replay
        for recreated in (trace,lineages):
            assert recreated.read_text(encoding="ascii") == (HERE/recreated.name).read_text(encoding="ascii")
    print("Third-segment verification passed.")


if __name__ == "__main__":
    main()
