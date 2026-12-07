# The BB(6) Holdout #696

**Recommended starting point:** [Exact Dynamics and Partial Results for the BB(6) Holdout 696](consolidated-note/README.md) brings the exact iteration, right and left bounds, conditional column comparison, and limitations of local descriptions into one account. Blank-tape halting remains open. The four source papers remain available in their original form:

- [Right-boundary safety and global progress](bb6-holdout-696.pdf)
- [Exact integer gap iteration](gap-iteration-note/README.md)
- [Anchored left-window reduction and locality obstructions](restart-note/README.md)
- [Right-window exclusion and producer ancestry](ancestry-note/README.md)

This repository accompanies *The BB(6) Holdout #696: Machine-Checked Right-Boundary Safety, Global Progress, and Obstructions to Local Certificates*, by **Xiang Qiu** (Independent researcher; GitHub: spacexun2).

**[Diderot preprint (OA:e5fb9868)](https://projectdiderot.com/papers/e5fb9868-07dc-4812-a85e-e4446a493a7d)** · [Read the paper (PDF)](bb6-holdout-696.pdf)

The [v1.5.1 release](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.5.1) updates [Right-Window Exclusion and Producer Ancestry for Busy Beaver Holdout 696](ancestry-note/README.md). The wider Lean certificate excludes state F at the moving cut from the trip-4,059 anchor onward. A separate finite blank-prefix check covers the earlier times.

The two earlier follow-up papers and their evidence archives are available in the [v1.4.2 release](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.4.2).

- [BB(6) Holdout #696 as an Exact Integer Gap Iteration](gap-iteration-note/README.md)
- [An Anchored Left-Window Reduction and Two Locality Obstructions for BB(6) Holdout #696](restart-note/README.md)

We study the six-state, two-symbol machine `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`, index 696 in Shawn Ligocki's BB(6) database. Its halting status from the blank tape remains open.

| Result | Verification |
| --- | --- |
| The blank run reaches the 119-cell certificate at step 2,594,120. After that step every halt lies at least 106 cells left of the current right record, and the head is never in state F at the first cell of the current last 100. | Lean kernel (696-78, 696-79). |
| From the blank tape the machine halts or reaches any specified right cut. Every infinite blank run has an unbounded right record. | Lean kernel (696-37). |
| The guarded right projection has a closed rank-zero set and a canonical 31-move source. An uninterrupted cycle acts on the exterior by an explicit affine map. | Lean kernel for the finite model and coefficient laws, written argument for the guarded raw projection, finite replay for entry on the blank prefix (696-22, 696-26 to 696-28, 696-32, 696-34, 696-47). |
| A protected template coefficient determines the next retreat between stable ordinary contacts. It excludes packing at a contact with preceding gap four. Particular local projections lose information needed for induction. | Lean kernel for coefficient identities and concrete obstructions, written tape geometry and finite replays for the stated extensions (696-61, 696-69, 696-73, 696-74, 696-80). |
| A tagged blank-run replay reaches 12,000,000 trips, or 75,591,826,694,092 defined transitions, with no halt in that prefix. | Finite computation (696-58). |

## Research note

[Read the English research note (PDF)](bb6-holdout-research-note.pdf). It records the proof obligations left open in five BB(6) case studies, the scope of the reductions and counterexamples, and a separate cost study for checking the reported #121010 halt. See the [source and supplemental proofs](notes/README.md) and the [evidence bundle and short checks](notes/evidence/README.md).

## Prior work

Most of the local theory of this machine is due to the [busy-beaver-explorer notes on #696](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB), which we cite at commit `51eea2e` (25 November 2026). In Lean, those notes prove that a round trip acts as Rule 102 on hole bits with an exact step count, also on the filled tape when isolated 1s occur. They also prove that the danger pattern halts, with its cost from the first F, and where any halt must come from. They develop the power-series algebra of the gap between an isolated 1 and the next wall: masks, prefix agreement, periodicity and the jump clock. By script and observation they enumerate the 12-window cycle of the right end, describe the wall countdown and the birth of isolated 1s, and replay the run to 5.2·10^13 steps.

Our trip transducer, stencil and ordinary step count are independent reproofs of those results, in atom coordinates. The results in the table above and the contributions listed in the paper's introduction are new. The last column of the [lemma ledger](LEMMAS.md) gives the attribution of each entry.

## Build

Install Python 3.10 or later and [elan](https://github.com/leanprover/elan) with Lean 4.34.0. From the repository root run:

```sh
python build.py
```

Use `python3` on hosts where that is the Python command. The script compiles all 93 Lean sources against the Lean standard library, starts from a fresh build directory, prints the axioms of the paper-cited formal declarations, and fails on admissions, compiled decision tactics, added axioms or unexpected cited axiom dependencies. No Mathlib is required. Use `--jobs 1` for a machine with limited memory or `--output PATH` to keep compiled modules and their logs in a directory of your choice.

With `--jobs 1`, a single Lean 4.34.0 process compiling `BoundaryGuard.lean` with cached imports on Windows reached a peak working set of **9.329 GiB** and a peak process commit charge of **9.731 GiB**. A smaller review host terminated this module with SIGKILL before Lean emitted a diagnostic. [Single-module measurement](build-records/boundary-guard-windows.log) · [Earlier full cold build and axiom audit](build-records/lean-4.34.0-cold-build.log)

The [strict-review cold build and axiom audit](build-records/strict-review-cold-build.md) used two workers and the proof sources and build files later committed in 8efce64. All 93 original proof modules compiled in an empty output directory, and all 90 cited declarations passed the audit. The full run took 2,125.94 seconds (35 min 26 s).

`python check_release.py` checks relative artifact links and source text. It checks the 93 original Lean hashes against the paper appendix and the supplemental proof hashes against [their own manifest](notes/lean.sha256). With [PyMuPDF](https://pypi.org/project/PyMuPDF/) installed, `python check_release.py --pdf` also scans the PDF text.

The [paper PDF](bb6-holdout-696.pdf) is at the repository root; `paper/build/main.pdf` is the same file as built. To regenerate it, run `pdflatex -no-shell-escape main.tex` three times from `paper/` with a LaTeX installation that includes PGF/TikZ. The included [main.bbl](paper/main.bbl) is the generated bibliography for a submission build without BibTeX. Independent Python checks and commands are documented in [paper/checks](paper/checks/README.md).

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
| `6x2.holdouts_181851.txt.gz` (archived locally as `BB6-seed-181851.txt.gz`) | `81c43b57e7fe618b5b42a961d0b02837caebb73fd80df7e68089c78c9d81aa1f` | [Shawn Ligocki's archive listed by the wiki](https://drive.google.com/uc?export=download&id=1YNwFCN6XJeDNKxxK5KbGHOAFOdIBvDb6) |
| `unknown.txt.gz` | `6fe9b83d5d9eb0c26c67e9a660b58592c4f94c782f5a662ab3bf2c69f4e05712` | [Shawn Ligocki's forum attachment](https://discuss.bbchallenge.org/uploads/short-url/xwzvBNZUNKDTkiBkuMe0n4j5u3u.gz) |

The two verified gzip files differ as archives and decompress to the same 7,637,742 bytes, with SHA-256 `23cf7435802d157b685840bba96a9d1ad4e11b2607587af9b40ec62fc6758b68`. The verifier requires one of the two listed gzip hashes and the exact decompressed hash. It checks the 181,851-entry count and the cited zero-based indices.

```sh
python -B paper/checks/review_examples.py --holdouts /path/to/BB6_holdouts_608.txt --database /path/to/6x2.holdouts_181851.txt.gz
```

Omit either option if the corresponding optional file is unavailable. The script reports the skipped part and still compares the Lean rule table, paper table and right seed and replays the local counterexamples.

## Trust and licensing

The formal results are checked against the Lean definitions of the transition table and machine semantics. Their interpretation as this BB(6) holdout also uses the correspondence of those definitions with the displayed raw table. The build allows only `propext`, `Quot.sound` and `Classical.choice` as cited axiom dependencies. Written proofs and finite computations are identified individually in the paper and ledger. The long replay uses one engine with local and spot checks.

Code and project data are licensed under [Apache-2.0](LICENSE). Paper text, figures and tables are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External sources are cited at the relevant claims.

## Changes in v1.3.1

The paper distinguishes the post-phase-18 entry into the guarded cycle from the post-phase-6 base of its affine formula. The revision also records the cold build and incorporates the strict-review corrections to the research note and reproduction commands. The original v1.3 evidence bundle remains the source of its finite data.

## Changes in v1.2.1

v1.2.1 clarifies the summary-certificate definition in Section 8. A completed trip has an edge to its next trip start or to its halting outcome, so a halt during the trip cannot satisfy the certificate vacuously. The splitting-witness lemma and the abstract now state exactly what the summaries fail to determine. The Lean sources are unchanged.

## Changes in v1.2

v1.2 adds a main results table, three figures, and a concise abstract. The figures show a head trip, the gap-four preparation for a dangerous contact, and the dependencies among the main results. The theorem statements and Lean sources are unchanged.

## Changes in v1.1

v1.1 corrects the attribution of prior work by busy-beaver-explorer in the paper, the ledger and the #696 dossier, and places the PDF at the repository root. It also completes the written argument for the handoff family of every endpoint width (Section 8), clarifies that a summary certificate asks each accepted configuration to have a defined next step, records the generator's convention for visits that enter in state A, fixes a missing plus sign in the cumulative congruence of `696-global-2026-11-28T1057/RESETS.md`, and makes `check_release.py` and the replay comparison in `696-campaign-2026-11-28T0710/verify.py` work on a plain Git clone and across line endings. No theorem statement changed.

## Citation

Cite the [Diderot preprint OA:e5fb9868](https://projectdiderot.com/papers/e5fb9868-07dc-4812-a85e-e4446a493a7d). The manuscript corresponds to [GitHub v1.3.2](https://github.com/spacexun2/bb6-holdout-696/tree/v1.3.2). The [v1.3 evidence release](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.3) contains the finite replay data and companion note.

```bibtex
@misc{qiu2026bb6696,
  author = {Qiu, Xiang},
  title = {The {BB(6)} Holdout \#696: Machine-Checked Right-Boundary Safety, Global Progress, and Obstructions to Local Certificates},
  year = {2026},
  howpublished = {Diderot preprint {OA:e5fb9868}},
  url = {https://projectdiderot.com/papers/e5fb9868-07dc-4812-a85e-e4446a493a7d}
}
```
