"""Check the fourth-segment Lean certificates and optionally rerun the census."""

import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def run(command, env, timeout):
    result = subprocess.run(
        command, cwd=HERE, env=env, text=True, encoding="utf-8", stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, timeout=timeout, check=True,
    )
    if result.stderr:
        print(result.stderr, end="", flush=True)
    return result.stdout


def verify_census():
    with (HERE / "source-census.tsv").open(encoding="ascii", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    old = [row for row in rows if row["kind"] in ("stock", "straddles")]
    assert [row["kind"] for row in old] == ["stock"] * 40 + ["straddles"]
    assert {(row["completed"], row["steps"], row["row"], row["cut"]) for row in old} == {
        ("1776592", "1658474837286", "1034", "53")
    }
    assert all(int(row["weight"]) > 1 for row in old)
    assert all((int(b["lo"]) - int(a["hi"])) % 3 == 1 for a, b in zip(old, old[1:]))
    assert max(int(row["hi"]) for row in old[:-1]) < 53
    assert tuple(old[-1][key] for key in ("lo", "hi", "word_hex")) == ("44", "86", "5b29")
    exports = [int(row["word_hex"], 16) for row in rows if row["kind"] == "export"]
    companions = [int(row["word_hex"], 16) for row in rows if row["kind"] == "companion"]
    assert exports == [0x1467, 0x440d] and companions == [0x11cb, 0x11cb]
    print("Census: 40 exterior seed blocks, one straddler, 40 type-1 gaps.")
    print("Measured exports: 0x1467 and 0x440d. Both companion words: 0x11cb.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--second-build", type=Path, help="additional compiled imports, if stored separately")
    parser.add_argument("--first-build", type=Path, help="additional compiled imports, if stored separately")
    parser.add_argument("--simulator", type=Path)
    parser.add_argument("--band", type=Path)
    args = parser.parse_args()
    if bool(args.simulator) != bool(args.band):
        parser.error("--simulator and --band must be given together")

    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        str(p.resolve()) for p in (build, args.second_build, args.first_build) if p is not None
    ))
    elan = shutil.which("elan")
    if elan is None:
        raise SystemExit("elan is required")
    version = "leanprover/lean4:v4.34.0"
    forbidden = ("sorryAx", "native_decide.ax", "Lean.ofReduceBool")
    for module in ("HistoryClocks", "CohortCertificate", "AfterShared"):
        path = HERE / f"{module}.lean"
        source = path.read_text(encoding="utf-8")
        assert not any(term in source for term in ("sorry", "native_decide"))
        result = run([elan, "run", version, "lean", "-o", str(build / f"{module}.olean"),
                      str(path)], env, 180)
        assert "warning:" not in result and not any(term in result for term in forbidden)
        print(f"\n{path.name}\n{result}", end="", flush=True)

    print(run([sys.executable, "-B", str(HERE / "inverse_certificate.py")], env, 60), end="")
    verify_census()
    if args.simulator:
        audit = build / "waiting-audit.txt"
        result = run([str(args.simulator.resolve()), str(args.band.resolve()), str(audit)], env, 185)
        assert result == (HERE / "source-census.tsv").read_text(encoding="ascii")
        assert audit.read_text(encoding="ascii") == (HERE / audit.name).read_text(encoding="ascii")
        print(audit.read_text(encoding="ascii"), end="")
        print("Blank replay census and independent waiting-turn scan match the recorded files.")
    print("Fourth-segment verification passed.")


if __name__ == "__main__":
    main()
