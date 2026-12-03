# BB(6) Holdout #696 as an Exact Integer Gap Iteration

Theorem 1 gives an exact hole-gap iteration verified in Lean. Proposition 2 traces a hypothetical halt to the exterior history of the producer of the first protected singleton deletion, with mixed kernel and written evidence. Proposition 3 gives the near-left exclusion by written induction and finite checks. The independent reviews were conducted in separate AI sessions. The written proofs remain unrefereed.

[Read the paper](note.pdf) · [TeX source](main.tex) · [Evidence archives](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.4.1) · [Novelty and attribution audit](NOVELTY.md)

Proposition 3 uses the first-wall analysis in *An Anchored Left-Window Reduction and Two Locality Obstructions for BB(6) Holdout #696*. Its companion archive is `bb6-696-restart-evidence.zip`. [Companion paper and evidence instructions](https://github.com/spacexun2/bb6-holdout-696/tree/v1.4.1/restart-note)

## Reproduce the checks

Use Python 3.11 or later with `pypdf`, Git, and Lean 4.34.0 with `leanchecker`. The companion archive is `bb6-696-gap-iteration-evidence.zip`. The repository distributes its SHA-256 in [evidence.sha256](evidence.sha256) alongside the manuscript, separately from the archive. From this directory, extract the archive to a separate empty directory and run the checks:

```sh
python -B pack_evidence.py /path/to/bb6-696-gap-iteration-evidence.zip --extract /path/to/extracted
python -B audit_numbers.py /path/to/extracted/evidence
python -B check_lean.py /path/to/extracted --base-repo /path/to/bb6-holdout-696 --controls
lean --trust=0 /path/to/extracted/evidence/near-miss-g8/PackedClip.lean
python -B check_exterior.py /path/to/extracted
python -B check_near_left.py /path/to/extracted/evidence --graph
```

The `check_lean.py` command builds the prerequisites from Git revision `009aae7f5a47b15c1b4020c433683840544fd27b`, rebuilds the exact gap theorem, and runs its executable controls. Use `--lean-path /path/to/base-olean` in place of `--base-repo` to reuse a compatible build. Use `--lean /path/to/lean` if the desired Lean binary is outside the search path. The near-left graph recreation uses Node.js. Omitting `--graph` runs the shorter exception checks. [Pinned Lean prerequisites](https://github.com/spacexun2/bb6-holdout-696/tree/009aae7f5a47b15c1b4020c433683840544fd27b)

The written [phase and schedule proof](SCHEDULE.md) is also included in the archive.

The archive includes the review records, mixed-evidence proofs, finite outputs, and exact theorem sources. The Lean command checks Theorem 1 and its controls. The complete recorded run from the pinned baseline is `evidence/N1-COLD-LEAN.log` in the archive. Some archived Lean sources document separately scoped components of Propositions 2 and 3. The short numerical check rereads archived outputs. The full replay checkpoint is represented by its counters, size, and two SHA-256 digests.

Build the manuscript with `python -B build_note.py` and Tectonic, or with `python -B build_note.py --engine pdflatex` and TeX Live. The bibliography is part of the source. [Numerical macro audit](NUMBERS-AUDIT.tsv)
