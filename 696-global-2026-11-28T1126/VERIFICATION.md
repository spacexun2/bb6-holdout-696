# Host verification for #696, global segment 3

## Kernel checks

The host ran Lean 4.34.0 (Windows release 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b). The full 67-batch replay compiled successfully in 483.76 seconds. These are the reported axiom sets from successful checks.

| Theorem | Axioms |
|---|---|
| `PositiveWitness.mainWitness`, `omittedNeighborChangesOutcome`, `lostProtectedMismatch` | `propext` |
| `PositiveWitness.clockTwoSchedule` | `propext`, `Classical.choice`, `Quot.sound` |
| `PositiveWitness.minSpanAfterUnitOrderObstruction`, `Global.prefixClockResidue` | `propext`, `Quot.sound` |
| `AnchorTrips.checked_sound`, `reads_eq`, `reached` | `propext`, `Classical.choice`, `Quot.sound` |
| `Anchor119.blank119`, `noFAtCurrent100FromBlank`, `haltLeftOfCurrent106FromBlank` | `propext`, `Classical.choice`, `Quot.sound` |
| `Holdout696.blank_anchor` | `propext`, `Classical.choice`, `Quot.sound` |
| `AnchorTrips.distanceCostWithTokens` | `propext`, `Quot.sound` |

No active proof in this segment, including the revised legacy `BlankAnchor.lean`, contains `sorry` or `native_decide`. The independent Python raw instruction and atom interpreters agree at all 2,114 returns of the prefix. Regeneration matches the versioned certificate byte for byte.

| Artifact | SHA-256 |
|---|---|
| `AnchorTripData.lean` | `3b6f3d21882b3e41c73567468e9320236e5ce29d9a597c2c111c110d2530255f` |
| `paper/build/main.pdf` | `55042cb666810b4b6bb1eacc6f7ee418a916811f927b3b28a5b2ca0022bb87c7` |
| `paper/build/main.log` | `0593200f017b72ef972af806cf9e85396ec1ab6a5661a0c1fbd4e09604ff3a3c` |

[Anchor build commands](ANCHOR.md#artifacts-and-replay) · [Positive-age proof and private runs](POSITIVE-AGE.md)

## Paper rebuild

Tectonic 0.17.0 exited successfully and produced 19 pages. The PDF and final TeX log were copied back and verified by hash. The added `zi4` package loaded, so the configured fallback of deleting its line was not used. The TeX log reports that `TU/zi4/m/n` is undefined and substitutes `TU/lmr/m/n`. It also reports that `TU/zi4/m/it` is undefined. The PDF therefore does not establish that the intended Inconsolata glyphs were rendered. The host also prints the Fontconfig default-configuration message.

The final log shows three overfull boxes and no undefined citation or reference warning.

| Source lines | Excess width |
|---|---:|
| `sec-prelim.tex:35–37` | 6.00153 pt |
| `sec-right.tex:39–41` | 4.86205 pt |
| `sec-obstructions.tex:167–173` | 6.7889 pt |

The compilation contains the source as supplied, including the old trust-status descriptions in `sec-right.tex` and `sec-repro.tex`. These descriptions should refer to 696-77 through 696-79 once the paper text is revised. [PDF](../paper/build/main.pdf) · Log
