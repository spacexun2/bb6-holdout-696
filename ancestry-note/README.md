# Right-Window Exclusion and Producer Ancestry for Busy Beaver Holdout 696

**Xiang Qiu · December 2026**

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Release and evidence ZIP](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.5.0)

**Blank-tape halting remains open.** This follow-up proves an anchored 125-cell right-window exclusion in Lean. It also reduces the blank-tape question to a first arrival in state D at a particular pair of zeros. The paper analyzes one and two residue runs, gives all-time producer span bounds of 31 and, for exactly two ordinary endpoints, 86, and studies limits of exact language descriptions on arbitrary guarded inputs. The language results use synthetic tapes whose blank reachability is unproved.

The evidence table in [the paper](main.pdf) identifies the Lean, written, and finite parts. Independent checks were conducted in separate AI sessions. No human expert has reviewed the full proof line by line.

## Reproduction

The release ZIP contains this directory's PDF, LaTeX, Lean sources (including the base and anchor dependencies), Python checks, prerequisite data, and archived transcripts. `SHA256SUMS` lists the package files by relative path. From the extracted directory, run `sha256sum -c SHA256SUMS` on systems with GNU coreutils.

With Lean **4.34.0** and Python 3, run:

```sh
python -B verify_lean.py --output /path/to/empty/build --bin-dir /path/to/lean/bin
```

The driver builds serially with `--trust=0` and replays the 24 paper modules with `leanchecker -v`. Use `--replay-only` with an existing build in that output directory. The [archived Lean transcript](records/VERIFY-LEAN.log) was produced before packaging using the matching cached imports. The portable driver and bundled source order were checked during packaging, and a cold rebuild of the bundle was outside this release check.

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
python -B scripts/collar_audit.py --width 244
```

The last command exhausts the larger window graph. The optional `pump24.py --rebuild30` and default 100,000-trip `orbit_rank.py` survey are auxiliary and were outside the archived verification run. The span bounds use the inverse-language calculation and the early blank cases, not a long forward sample.

Run `pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex` twice to compile the paper. Cite *Right-Window Exclusion and Producer Ancestry for Busy Beaver Holdout 696*, Xiang Qiu (2026), and the [versioned release](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.5.0).

The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code follows the repository's Apache-2.0 license.
