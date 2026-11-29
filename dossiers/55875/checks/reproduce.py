"""Run the existing bounded validation cases without external dependencies."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent.parent
CHECKS = {
    "scalar": ("checks/synthesis/verify_scalar55875.py",),
    "bell": ("checks/synthesis/bell_55875.py",),
    "odd": ("checks/synthesis/fold-odd/verify.py",),
    "even": ("checks/synthesis/fold-even/recovery.py", "--raw"),
    "affine": ("checks/synthesis/affine55875.py", "--last", "128"),
    "cosets": ("checks/synthesis/no_periodic55875.py", "--power", "1024", "--samples", "1000",
               "--show", "23040"),
    "modulus": ("checks/synthesis/modulus_witness.py", "--modulus", "23040"),
    "valuation": ("checks/forward/valuation.py", "--rounds", "2048"),
    "window": ("checks/forward/shadow.py",),
    "witnesses": ("checks/forward/witnesses.py",),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=CHECKS)
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--timeout-seconds", type=int, default=120,
                        help="timeout for each subprocess (default: %(default)s seconds)")
    args = parser.parse_args()
    if args.timeout_seconds < 1:
        parser.error("--timeout-seconds must be a positive integer")
    if args.list:
        print(*CHECKS, sep="\n")
        return
    names = (args.only,) if args.only else CHECKS
    for name in names:
        command = CHECKS[name]
        print(f"\n[{name}] python -B {' '.join(command)}", flush=True)
        try:
            result = subprocess.run(
                [sys.executable, "-B", "-X", "utf8", *command], cwd=ROOT,
                timeout=args.timeout_seconds, check=True, capture_output=True,
                text=True, encoding="utf-8",
            )
        except subprocess.TimeoutExpired:
            parser.exit(1, f"[{name}] timed out after {args.timeout_seconds} seconds. "
                           "Increase --timeout-seconds to retry.\n")
        output = result.stdout.strip()
        if name == "affine":
            rows = [json.loads(line) for line in output.splitlines()]
            assert all(row["result"] == "proved branch" for row in rows)
            assert [(row["v"], row["base"], row["increment"]) for row in rows] == [
                (v, base, increment)
                for v in range(2, 129)
                for base, increment in ((3, 0), (5, 0), (7, 2))
            ]
            output = f"{len(rows)} successful symbolic cases across 127 valuations"
        print(output)
        print(f"PASS {name}")
    print(f"\nPASS {len(names)} bounded checks")


if __name__ == "__main__":
    main()

