# Right-Window Exclusion and Producer Ancestry for Busy Beaver Holdout 696

**Xiang Qiu · December 2026**

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Release and evidence ZIP](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.5.1)

**Blank-tape halting remains open.** This follow-up proves an anchored 125-cell right-window exclusion in Lean. It also reduces the blank-tape question to a first arrival in state D at a particular pair of zeros. The paper analyzes one and two residue runs, gives all-time producer span bounds of 31 and, for exactly two ordinary endpoints, 86, and studies limits of exact language descriptions on arbitrary guarded inputs. The language results use synthetic tapes whose blank reachability is unproved.

Release v1.5.1 strengthens the right-window result. Starting at step
9,224,817, Lean verifies that the head can never be in state F at the
moving cut $R-118$. The separate literal blank-prefix check covers
steps 0 through 9,224,816. For this anchor and closure construction,
each width from 119 through 142 admits an abstract F1 at the cut.

The evidence table in [the paper](main.pdf) identifies the Lean, written, and finite parts. Independent checks were conducted in separate AI sessions. No human expert has reviewed the full proof line by line.

## Reproduction

The release ZIP contains this directory's PDF, LaTeX, Lean sources (including the base and anchor dependencies), Python checks, prerequisite data, and archived transcripts. `SHA256SUMS` lists the package files by relative path. From the extracted directory, run `sha256sum -c SHA256SUMS` on systems with GNU coreutils.

Install Lean **4.34.0** and Python 3. Choose either a cold build from
the bundled sources or a build using matching compiled imports.

**Cold build.** For v1.5.0 an independent review rebuilt all 72 original
modules on x86-64 Linux with the official Lean 4.34.0 distribution
(commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`).
On that host, `AnchorTripData.lean` alone took 743 seconds and reached
3,810,968 KiB (about 3.63 GiB) peak resident memory. The driver's default
120-second and 1,024 MB limits target cache-assisted use and are too
small for that cold build. The independent replay used the following
per-module ceilings. Choose them only on a machine with adequate memory.

```sh
python -B verify_lean.py --output /path/to/empty/build --bin-dir /path/to/lean/bin --memory-mb 8192 --timeout 3600
```

**Cached build.** If you have matching v1.5.0 Lean outputs from the
same toolchain and platform, pass them with `--imports`. Repeat
that option for multiple directories in dependency search order. If
you already have all outputs, add `--replay-only`.

```sh
python -B verify_lean.py --output /path/to/empty/build --bin-dir /path/to/lean/bin --imports /path/to/matching/build
```

The driver builds serially at trust level zero, then replays the
`Producer*`, `RightWindow125*` and `RightWindow143*` modules with
`leanchecker -v`. Use only compiled imports built with the corresponding
bundled sources, toolchain and platform. For v1.5.1, the Windows
cache-assisted run built 75 new modules and replayed all 99 paper
modules. The [Lean transcript](records/VERIFY-LEAN.log) records the
replayed modules and axiom reports. The [finite right-window transcript](records/VERIFY-WINDOW143-PYTHON.log)
records the blank-prefix check, graph counts and digests.

The [archived Python transcript](records/VERIFY-PYTHON.log) records the completed checks. From this directory, the following commands reproduce the principal finite checks:

```sh
python -B scripts/producer_basin.py
python -B scripts/image_filtration.py
python -B scripts/backwards.py
python -B scripts/pump24.py
python -B scripts/short_checks.py span 29 30
python -B scripts/short_checks.py q 70 71 72 73 74 75 76 77 78 79 80 81 82 83
python -B scripts/short_checks.py early
python -B scripts/short_checks.py pump
python -B scripts/descending_folds.py
python -B scripts/unary_budget.py
python -B scripts/short_checks.py rank
python -B scripts/short_checks.py rank-controls
python -B scripts/right_window_audit.py
python -B scripts/collar_audit.py --width 244
```

`right_window_audit.py` checks every clock before the trip-4,059 anchor
and compares the closed graphs for widths 119 through 143. To regenerate
the width-143 Lean tables and batch sources, run it with
`--only-143 --certificate /path/to/cert.json`, then run
`python -B scripts/generate_window143.py /path/to/cert.json`.
The width-244 command exhausts a larger graph. The optional
`pump24.py --rebuild30` and default 100,000-trip `orbit_rank.py` survey
are auxiliary and were outside the archived verification run.
The span bounds use inverse languages and early blank cases.

Run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex` twice to compile the paper. Cite *Right-Window Exclusion and Producer Ancestry for Busy Beaver Holdout 696*, Xiang Qiu (2026), and the [versioned release](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.5.1).

The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code follows the repository's Apache-2.0 license.
