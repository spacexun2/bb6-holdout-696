"""Rebuild the campaign's proofs in a separate directory with official Lean 4.34.0."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic


HERE = Path(__file__).resolve().parent
BASELINE = HERE.parent / "696-focus-2026-11-27T2353"
TOOLCHAIN = "leanprover/lean4:v4.34.0"


def execute(args, cwd, env, timeout):
    start = monotonic()
    print(f"\n{cwd.name}  {args[-1]}", flush=True)
    run = subprocess.run(args, cwd=cwd, env=env, timeout=timeout, check=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         encoding="utf-8", errors="replace")
    if run.stdout:
        print(run.stdout, end="", flush=True)
    for marker in ("sorryAx", "native_decide.ax", "declaration uses"):
        if marker in run.stdout:
            raise RuntimeError(f"{args[-1]} reported {marker}")
    print(f"Passed in {monotonic()-start:.2f} s", flush=True)


def check_generated(build, env):
    generated = build / "generated"
    generated.mkdir(exist_ok=True)
    for script, arg, name in (
        ("extended_window.py", "--lean", "WindowData.lean"),
        ("wide_suffix.py", "--generate", None),
        ("late_suffix.py", "--generate", None),
        ("oriented_suffix.py", "--lean", "OrientedData.lean"),
        ("boundary_guard.py", "--lean", "BoundaryGuardData.lean"),
    ):
        target = generated / name if name else generated
        execute([sys.executable, "-B", script, arg, str(target)], HERE, env, 120)
    for result in sorted(generated.glob("*.lean")):
        source = HERE / result.name if result.name == "WindowData.lean" else HERE / "wide" / result.name
        assert result.read_text(encoding="utf-8") == source.read_text(encoding="utf-8"), result.name
    print("Generated Lean data and proof batches reproduced after newline normalization.")


def check_lean(build, env, include_wide):
    elan = shutil.which("elan")
    if elan is None:
        raise SystemExit("elan must be on PATH (dot-source Enter-BB6Lean.ps1 on the host).")
    tool = [elan, "run", TOOLCHAIN, "lean"]
    execute([*tool, "--version"], HERE, env, 60)
    sources = [
        BASELINE / "RightCycle.lean",
        *(HERE / p for p in (
            "TripTransducer.lean", "TapeParse.lean", "TapeEquiv.lean", "OrdinaryObstruction.lean", "ReturnSafety.lean",
            "ForwardVisits.lean", "TapeShape.lean", "WindowData.lean", "ExtendedWindow.lean",
            "EndpointRule102.lean", "Rule102Cyclic9.lean", "A/CutWitness.lean",
            "A/WideFrame.lean", "C/LeftWitness.lean", "WideFast.lean",
            "WideCertificate.lean", "WideSemantics.lean", "WideInvariant.lean",
            "wide/WideData.lean", "wide/LateWindowData.lean", "wide/LateWindow.lean",
            "wide/LateInterface.lean", "wide/LateExport.lean", "wide/OrientedData.lean",
            "wide/Oriented121.lean", "wide/RightPackets.lean", "wide/BoundaryFeed.lean",
            "wide/BoundaryGuardData.lean", "wide/BoundaryGuard.lean",
            "wide/SyntheticGate.lean",
        )),
    ]
    if include_wide:
        sources.extend(sorted((HERE / "wide").glob("WideBatch*.lean")))
        sources.extend(HERE / "wide" / x for x in ("WideChecked.lean", "AnchorInterface.lean"))
    for path in sources:
        artifact = build / (path.stem + ".olean")
        execute([*tool, "-o", str(artifact), path.name], path.parent, env, 600)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--wide", action="store_true", help="check all 510 raw suffix rows and aggregate the proof")
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(build)
    env["PYTHONIOENCODING"] = "utf-8"
    check_generated(build, env)
    check_lean(build, env, args.wide)
    for folder, command in (
        ("", ["check_trip.py"]), ("", ["check_reset.py"]), ("", ["check_orientation.py"]),
        ("", ["trace_wall_roots.py"]), ("", ["cyclic_signature.py"]), ("", ["boundary_feed.py"]),
        ("", ["boundary_guard.py", "--replay"]),
        ("", ["extended_window.py","--trips","8000"]),
        ("A", ["suffix_probe.py"]), ("B", ["check_two_walls.py"]),
        ("C", ["left_edge.py","--trips","8000"]), ("C", ["left_edge.py","--synthetic"]),
        ("C", ["check_front_clip.py"]),
    ):
        execute([sys.executable, "-B", *command], HERE / folder, env, 120)
    print("Full campaign verification passed." if args.wide else "Quick campaign verification passed.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout, end="", file=sys.stderr)
        raise

