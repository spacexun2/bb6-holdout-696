# The left-end closure and first-wall obligation for BB(6) holdout #696

This note by Xiang Qiu connects Explorer's left-window closure to a blank-tape Lean anchor, gives exact conditions for a regular first-wall interval to stay safe, and exhibits two obstructions to proving that safety from local summaries. It also checks that the actual right neighbor rules out one specific synthetic path. The halting status is open.

[Read the research note (PDF)](note.pdf). The proof snapshot used here is [v1.3.2](https://github.com/spacexun2/bb6-holdout-696/tree/009aae7f5a47b15c1b4020c433683840544fd27b). The window closure and traveling profile are due to Explorer [#658](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/658) and [#662](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/662), respectively. The evidence archive contains our independent checks and constructed witnesses. Explorer code is cited upstream.

## Verify the evidence

Use Python 3.10 or later and Node.js 18 or later. From the repository root, with the companion archive available as a sibling or at another explicit path, run:

    python -B restart-note/pack_evidence.py ../bb6-696-restart-evidence.zip --extract evidence-696
    python -B restart-note/reproduce.py evidence-696

Use an output directory outside the repository if you also intend to run the repository-wide release check. The archive checker validates every member digest, member paths, snapshot and witness formats, public text, and the identity of the included PDF. The second command compares regenerated numerical macros with the note. It includes the padded graph counts and blank-window membership, short marker checks, sharpness examples, the full independent raw replay of the reverse witness, the anchored right clock, cohort-word replay, and the depth-ratio test on the archived snapshots. The 60-billion-step contact table and long-run cohort data are included as fixed inputs. The short check reads them and does not repeat the long simulations.

Useful focused checks, from the extracted evidence tree's machine directory:

    python -B codex/left_window_probe.py
    python -B codex/marker_compensation.py
    python -B codex/lead_closure.py
    python -B codex/window_wall_split.py
    python -B codex/wall_schedule.py
    node reviews/reverse-independent/replay.mjs
    python -B reviews/right-clock-2026-12-01/check.py
    python -B codex/cohort_age.py codex/cohort-age.tsv 6500000

The witness uses one byte per tape cell. The snapshot files are gzip archives of ASCII tape bits. The same archive includes the C++20/AVX2 source and lookup table used for the cohort export. The packed-engine replay is finite evidence. The kernel checks below have their own scope.

## Kernel checks and typesetting

Build the proof snapshot into a separate empty directory using the repository's `build.py --output` option with Lean 4.34.0, or reuse the matching base build. Pass the directory containing `Anchor119.olean` to the restart checker:

    python -B restart-note/check_lean.py evidence-696 --lean-path /path/to/base-olean

The restart checker audits ten certificate sources and their printed axiom dependencies. The full left projection is checked by finite script. The raw correspondence for the interval calculations and the unbounded synthetic schedule uses the written proof. The base 93 Lean file digests are covered by the parent repository checker.

From the note source directory, run `pdflatex -no-shell-escape main.tex` twice, or run `tectonic main.tex`. The bibliography is part of the TeX source. Code and data have the repository's Apache-2.0 license. The note text is under CC BY 4.0.
