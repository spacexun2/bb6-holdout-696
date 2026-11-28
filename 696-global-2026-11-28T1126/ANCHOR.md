# #696 — Kernel composition of the blank-to-window prefix

## Proof structure

The runtime semantics is the original `Holdout696.run` on two finite lists with implicit blank tails. Nothing about the right window is assumed in order to execute the prefix.

1. The Lean parser splits a successful input into ordinary atoms, safe tokens and the first B0 delimiter. Its soundness theorem states the exact list decomposition. The verified trip transducer then gives the written tape, raw cost, returned head and right record.
2. For lookahead only, the checker appends two zero cells. The old tape equivalence theorem shows that this preserves every raw read and transfer. The entire trip is transferred back to the implicit-blank semantics through its integer tape key. The checker computes the new leftward head and the maximum right record, and sums the exact raw trip costs.
3. There are 67 consecutive checks of at most 32 trips. The generator supplies only checkpoint words, coordinates and expected costs. Lean checks every adjacent pair and composes the results with the raw execution concatenation law. The initial word, head and record are all zero and denote the original blank configuration.
4. The final proof uses the raw tape-shape invariant to recover the full list from its key and to establish blankness beyond the right record. It checks that the list slice beginning at coordinate \(-3\) is the actual row-zero word of the existing 119-cell certificate, through coordinate 115. The resulting theorem can be used directly with that certificate.

The exact prefix has 2,594,120 successful raw steps. It consists of 2,114 returns to A at the next fresh blank. The independent raw-and-atom replay counts 950 zero-atom returns, 1,164 nonempty returns and 37 returns containing a safe token. Each zero-atom return costs three steps. The general kernel theorem `distanceCostWithTokens` proves \(4L-1-6(k+t)\) for a delimiter at distance \(L\), with \(k\) ordinary atoms and \(t\) safe tokens. [Trip checker](AnchorTripKernel.lean) · [Generated checks](AnchorTripData.lean) · [Raw anchor and right-boundary corollaries](Anchor119.lean) · [Trip cost](AnchorCost.lean)

## Artifacts and replay

The former `BlankAnchor.lean` API is a compatibility wrapper deriving the old 100-cell assertion from the full kernel proof. No native evaluator is used for either. The general continuation theorem establishes right-boundary safety after the finite checkpoint on the blank run. It still permits a halt farther left. [Compatibility module](../696-focus-2026-11-27T2353/BlankAnchor.lean)

The [repository build](../README.md#build) checks the proof and its dependencies. For a separate byte-for-byte check of the generator, run `python -B generate_anchor.py PATH` from this directory with a writable output path outside the release tree. Compare the generated file with `AnchorTripData.lean` using SHA-256.

The active files print their axiom dependencies. The finite proof data begin at the actual blank state rather than at the first measured suffix. [Generator](generate_anchor.py) · [Proof ledger](../LEMMAS.md)

The Windows host checked all 67 batches in 483.76 seconds with Lean 4.34.0. Regeneration gave identical bytes with SHA-256 `3b6f3d21882b3e41c73567468e9320236e5ce29d9a597c2c111c110d2530255f`. The replay composition, full anchor, legacy 100-cell result, and both blank-run corollaries report only `propext`, `Classical.choice`, and `Quot.sound`. [Build transcript](VERIFICATION.md)
