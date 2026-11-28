"""Reproduce the second #696 campaign without native decision procedures."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic


HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.34.0"
BAND_MODULES = ("WideBandTypes", "WideBand96Data", "WideBandCheck", "WideBandBatch0",
                "WideBandBatch1", "WideBandBatch2", "WideBandBatch3", "WideBand96")
BAD_OUTPUT = ("sorryAx", "native_decide.ax", "declaration uses 'sorry'")


def complete(args, directory, env, timeout):
    start = monotonic()
    print(f"\n{directory.name}  {args[-1]}", flush=True)
    out = subprocess.run(args, cwd=directory, env=env, timeout=timeout, check=False,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         encoding="utf-8", errors="replace")
    print(out.stdout, end="", flush=True)
    if out.returncode:
        raise SystemExit(out.returncode)
    if any(s in out.stdout for s in BAD_OUTPUT):
        raise SystemExit("Verification output contained a non-kernel certificate dependency.")
    print(f"Passed in {monotonic()-start:.2f} s", flush=True)


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous-build", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--band", action="store_true", help="include the heavier 96-cell kernel batches")
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    generated = build / "generated"
    generated.mkdir(exist_ok=True)
    previous = args.previous_build.resolve()
    assert (previous / "BoundaryFeed.olean").is_file()
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, (build,previous)))
    env["PYTHONIOENCODING"] = "utf-8"
    python = [sys.executable, "-B"]
    complete([*python,"band96.py","--lean",str(generated/"WideBand96Data.lean")],HERE,env,90)
    for target in generated.glob("WideBand*.lean"):
        assert target.read_text(encoding="utf-8") == (HERE / target.name).read_text(encoding="utf-8")
    print("The regenerated Lean table and its proof batches match the saved artifacts.")
    elan = shutil.which("elan")
    if elan is None:
        raise SystemExit("elan is required (on the host, dot-source Enter-BB6Lean.ps1).")
    lean = [elan,"run",TOOLCHAIN,"lean"]
    complete([*lean,"--version"],HERE,env,60)
    for rel in ("PairedClocks.lean", "B/PairRaceWitness.lean", "C/FirstFEpisode.lean", "SyntheticCascade.lean",
                "DeepRepairPrefix.lean", "BandExtension.lean", "LeadingMarker.lean", "MarkerWitness.lean",
                "OrdinaryStencil.lean", "RepairCongruence.lean", "DoubleRepairWitness.lean"):
        file = HERE / rel
        complete([*lean,"-o",str(build/(file.stem+".olean")),file.name],file.parent,env,480)
    if args.band:
        for module in (*BAND_MODULES, "SteadyFeed", "SourceOutlet"):
            complete([*lean,"-o",str(build/(module+".olean")),module+".lean"],HERE,env,600)
    for rel in ("paired_replay.py", "composed_clips.py", "B/check_race.py", "C/replay.py", "marker_lookahead.py",
                "cascade_replay.py", "repair_replay.py", "lineage_replay.py", "replacement_probe.py",
                "band_stationarity.py", "band_extension.py", "band_quotient.py", "ghost_tape.py", "steady_feed.py"):
        file = HERE / rel
        complete([*python,file.name],file.parent,env,110)
    print("Second campaign with the 96-cell kernel certificate passed." if args.band else
          "Second campaign short checks passed.")


if __name__ == "__main__":
    verify()
