# Strict-review cold build

The Windows run started from an empty output directory with two workers. It used Lean 4.34.0, target `x86_64-w64-windows-gnu`, Lean commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, and CPython 3.12. It compiled all 93 original main-paper Lean modules and audited 90 cited declarations in 2,125.94 seconds (35 min 26 s).

The invocation below reproduces the original arguments with its two absolute host paths represented by placeholders.

```text
python -B -u build.py --lean "<path-to-Lean-4.34.0-executable>" --jobs 2 --output "<empty-output-directory>"
```

The run began before the local revision was committed. The following build and audit inputs are byte-identical to commit `8efce64cd80eafc232fb16ddefc070f381658c12`. The [artifact appendix](../paper/app-artifacts.tex) lists the SHA-256 of every main Lean source. Those 93 source files and the four inputs below retain the same hashes in this revision.

| Input | SHA-256 |
| --- | --- |
| [build.py](../build.py) | `03bdc0895c26aa4c12c3ddadbd3e06d27d9710e37b5b5d60ca58365ea4442352` |
| [audit_build.py](../audit_build.py) | `0b52be4ac5fdd80bb8ad0250b64286bd7594e63bcf2291eb8d052281b80b8934` |
| [paper/ledger-map.tsv](../paper/ledger-map.tsv) | `27c8e2992e84c82a325bb5b9c9e657f12754599e4891360c04f7f32008d49d02` |
| [paper/app-artifacts.tex](../paper/app-artifacts.tex) | `d00f44e129429d40a055a91ebd10d22205f0fc8d6c56a5f4c5dd729fe5823bfb` |

[Complete console output](lean-4.34.0-strict-review-cold-build.log) has SHA-256 `471eb9e5ddfcf879ada0be4faeea91ef107934f6f154caa891207ef404e7daa9`. This run covers the main-paper build and its axiom audit. The supplemental modules use the [separate build entry point](../notes/README.md#check-the-supplemental-proofs).
