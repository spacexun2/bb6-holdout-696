# The BB(6) Holdout #696

This repository accompanies *The BB(6) Holdout #696: Machine-Checked Right-Boundary Safety, Global Progress, and Obstructions to Local Certificates*, by **spacexun2** (Independent researcher).

We study the six-state, two-symbol machine `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`, index 696 in Shawn Ligocki's BB(6) database. Its halting status from the blank tape remains open.

| Result | Verification |
| --- | --- |
| The blank run reaches the 119-cell certificate at step 2,594,120. After that step every halt lies at least 106 cells left of the current right record, and the head is never in state F at the first cell of the current last 100. | Lean kernel (696-78, 696-79). |
| From the blank tape the machine halts or reaches any specified right cut. Every infinite blank run has an unbounded right record. | Lean kernel (696-37). |
| The guarded right projection has a closed rank-zero set and a canonical 31-move source. An uninterrupted cycle acts on the exterior by an explicit affine map. | Lean kernel for the finite model and coefficient laws, written argument for the guarded raw projection, finite replay for entry on the blank prefix (696-22, 696-26 to 696-28, 696-32, 696-34, 696-47). |
| A protected template coefficient determines the next retreat between stable ordinary contacts. It excludes packing at a contact with preceding gap four. Particular local projections lose information needed for induction. | Lean kernel for coefficient identities and concrete obstructions, written tape geometry and finite replays for the stated extensions (696-61, 696-69, 696-73, 696-74, 696-80). |
| A tagged blank-run replay reaches 12,000,000 trips, or 75,591,826,694,092 defined transitions, with no halt in that prefix. | Finite computation (696-58). |

## Build

Install Python 3.10 or later and [elan](https://github.com/leanprover/elan) with Lean 4.34.0. From the repository root run:

```sh
python build.py
```

Use `python3` on hosts where that is the Python command. The script compiles all 93 Lean sources against the Lean standard library, starts from a fresh build directory, prints the axioms of the paper-cited formal declarations, and fails on admissions, compiled decision tactics, added axioms or unexpected cited axiom dependencies. No Mathlib is required. Use `--jobs 1` for a machine with limited memory or `--output PATH` to keep compiled modules and their logs in a directory of your choice.

`python check_release.py` checks relative artifact links, source text and the 93 hashes against the paper appendix. With [PyMuPDF](https://pypi.org/project/PyMuPDF/) installed, `python check_release.py --pdf` also requires a scan of the rendered PDF text.

The [paper PDF](paper/build/main.pdf) is included. To regenerate it, run `tectonic --keep-intermediates --keep-logs main.tex` from `paper/`. The included [main.bbl](paper/main.bbl) is the generated bibliography for a submission build without BibTeX. Independent Python checks and commands are documented in [paper/checks](paper/checks/README.md).

## Contents

- [Paper](paper/main.tex), including its source, bibliography, PDF and independent replay checks.
- [Lemma ledger](LEMMAS.md), with precise statements, dependencies, reproducible evidence and attribution.
- Machine dossiers [#696](dossiers/696/README.md), [#58953](dossiers/58953/README.md), [#55875](dossiers/55875/README.md) and [#36869](dossiers/36869/README.md).
- `696-*/` and `58953-recon-*/` contain the Lean proofs in their original layout, together with the original project generators, simulators, English proof notes and recorded evidence.

## External snapshot data

The community snapshots are cited through their sources and supplied by the reader for the optional index checks. They are absent from this repository.

| Input | SHA-256 | Source |
| --- | --- | --- |
| `BB6_holdouts_608.txt` | `a5229ff6abd03dd30c59784c0d4e1465754991d197878c139951860ddcab556a` | [Frozen 608-entry list](https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt) |
| `BB6-seed-181851.txt.gz` | `81c43b57e7fe618b5b42a961d0b02837caebb73fd80df7e68089c78c9d81aa1f` | [Shawn Ligocki's database release](https://discuss.bbchallenge.org/t/shawns-bb-6-holdouts/136) |

```sh
python -B paper/checks/review_examples.py --holdouts /path/to/BB6_holdouts_608.txt --database /path/to/BB6-seed-181851.txt.gz
```

Omit either option if the corresponding optional file is unavailable. The script reports the skipped part and still compares the Lean rule table, paper table and right seed and replays the local counterexamples.

## Trust and licensing

The formal results are checked against the Lean definitions of the transition table and machine semantics. Their interpretation as this BB(6) holdout also uses the correspondence of those definitions with the displayed raw table. The build allows only `propext`, `Quot.sound` and `Classical.choice` as cited axiom dependencies. Written proofs and finite computations are identified individually in the paper and ledger. The long replay uses one engine with local and spot checks.

Code and project data are licensed under [Apache-2.0](LICENSE). Paper text, figures and tables are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External sources are cited at the relevant claims.

## Citation

Use [the v1.0 release tag](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.0) for the release version.

```bibtex
@misc{spacexun2bb6696,
  author = {spacexun2},
  title = {The {BB(6)} Holdout \#696: Machine-Checked Right-Boundary Safety, Global Progress, and Obstructions to Local Certificates},
  year = {2026},
  howpublished = {GitHub, tag v1.0},
  url = {https://github.com/spacexun2/bb6-holdout-696}
}
```
