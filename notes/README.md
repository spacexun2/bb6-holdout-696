# Reductions and Obstructions in Five BB(6) Case Studies

Xiang Qiu, 29 November 2026. The [research note](../bb6-holdout-research-note.pdf) reviews six blank-tape starts in five case studies, with a separate feasibility study for #121010. The [main #696 paper](../bb6-holdout-696.pdf) and its original proof build have their own artifacts.

## Build the note

From this directory, run `pdflatex -no-shell-escape main.tex` three times. The bibliography is embedded in the source. The reported measurements and finite counts are stored in `numbers.tex`. The appendix is built from `lean-axioms.tex`.

## Evidence

The [evidence bundle instructions and manifest](evidence/README.md) give a short runnable check for every case and distinguish the included endpoint records from the full R02 checkpoint data.

## Check the supplemental proofs

With Lean 4.34.0 on PATH and Python 3.10 or later, run this from the repository root:

```sh
python -B notes/check_lean.py
```

The script builds the self-contained modules in a temporary directory, prints the declared axiom dependencies and checks for unexpected proof commands. The table in the note selects the declarations cited in the case studies. The [lemma ledger](../LEMMAS.md) records their interfaces and separates kernel results, written arguments and finite observations. The supplemental [hash manifest](lean.sha256) covers the sources in `lean/`.

The #121010 checkpoint interface requires an external input. Obtain `lean/Adic/Basic.lean` from the [pinned Explorer vampire-family tree](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/71c0e48b22107502e161144e9552b7870b253be9/bb6-vampire-family) and verify its SHA-256 is `3b00a8ce8a1958937c0c1a0a2b2abb75d6424c965aff9061c8498bc96358a48a`. From that external tree's `lean/` directory compile it using `lean -o Adic/Basic.olean Adic/Basic.lean`. Pass that directory to the build with `python -B notes/check_lean.py --adic /path/to/explorer/lean`. This checks the abstract checkpoint composition only. The arithmetic pilot and time projections in the note remain finite measurement and extrapolation, respectively.

The note text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Supplemental code and project data are licensed under [Apache-2.0](../LICENSE).
