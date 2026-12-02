"""Typeset this note in a temporary output directory."""
import argparse
import calendar
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("tectonic", "pdflatex"), default="tectonic")
    parser.add_argument("--cached", action="store_true", help="require Tectonic's local cache")
    args = parser.parse_args()
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", str(calendar.timegm((2026, 12, 2, 0, 0, 0))))
    with tempfile.TemporaryDirectory(prefix="gap-note-") as tmp:
        if args.engine == "tectonic":
            cmd = ["tectonic", "--keep-logs", "--outdir", tmp]
            if args.cached:
                cmd.append("--only-cached")
            subprocess.run([*cmd, "main.tex"], cwd=HERE, env=env, check=True)
        else:
            cmd = ["pdflatex", "-halt-on-error", "-file-line-error", "-no-shell-escape",
                   "-output-directory", tmp, "main.tex"]
            for _ in range(2):
                subprocess.run(cmd, cwd=HERE, env=env, check=True)
        log = (Path(tmp) / "main.log").read_text(encoding="utf-8", errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "undefined" in line.lower():
                raise SystemExit(line)
        shutil.copyfile(Path(tmp) / "main.pdf", HERE / "note.pdf")


if __name__ == "__main__":
    main()
