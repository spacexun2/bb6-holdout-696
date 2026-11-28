# BB(6) holdout 36869 — two-round heights and remaining fuel

**Status.** Blank-tape halting remains open in the sources checked. This dossier establishes structural lemmas for successful rounds and identifies what is still needed to extend their success indefinitely.

| Identifier | Value |
|---|---|
| Transition table | `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` |
| Shawn database index, zero-based | 36869 |
| 2026-10-30 holdout snapshot line, one-based | 142 |
| Initial configuration | State A, head at 0, both sides blank |
| Undefined instruction | D reading 1 |
| Related machine | #83189, `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`, has a corresponding conditional theorem using the same token dynamics |

A global left-right reflection preserves the blank-start halting property. The related #83189 has its own initialization and machine-to-token bridge. The shared sufficient condition transfers through those bridges and leaves open an unconditional blank-start equivalence. [Frozen snapshot](https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt) · [Related machine](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---)

## Public starting point

The Explorer seventh pass proves `nonhalt_of_need`. If every starting tape `x W` from round 9 onward satisfies `nx W ≤ 1`, the blank machine never halts. Round 9 occurs at 5,848 executed transitions. The separate `Need.lean` supplies the sufficient fuel recurrences and the initial checked tape. The eighth pass reports a protected periodic suffix as a possible route, with height monotonicity and preservation of the exact periodic layers still open in that source. [Seventh-pass reduction](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean/Fuel.lean) · [Fuel definitions](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean/Need.lean) · [Eighth-pass update](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/542)

## Four local results

Use L for a doubler, O/I for the two digits, and \(x,z\) for the two normalized defects. A successful round ends its single A visit with a clean token word. The proof and exact normalization conventions are in [the complete derivation](HEIGHT-LEMMA.md).

| Result | Precise statement and relation to `nonhalt_of_need` |
|---|---|
| **Exact alternating front** | For \(m\ge2\), \(X_m=L^m x O L^{m-1}I R\) maps to \(Z_{m+1}\), and \(Z_m=L^m z L^{m-1}O R\) maps to \(X_m\), whenever the respective visit finishes cleanly. \(R\) is a clean remainder; the final displayed O in \(Z_m\) can be blank. The genuine round 10 at step 13,964 has front \(Z_5\). Thus \(m\) increases every two successful rounds by exactly one, with no assumption on the digit distribution. The seventh-pass theorem supplies the clean-round obligation this law would have to help discharge. |
| **Two-round height monotonicity** | Height is the number of L tokens minus the number of digit tokens before the cut. For either front above, two clean rounds give \(h_{k+2}(p)\ge h_k(p)\) at every shared cut of the three round words. The fixed re-encoding after an \(x\)-round supplies the two units that a \(z\)-round can lose. The seventh-pass hypothesis needs safety at each round; this bound propagates information about previously shared cuts. |
| **Weighted sufficient fuel bound** | By grouping the existing suffix recurrence into \(X=n_x-1\) and \(E=n_e/2\) modes, the normalized demand is bounded by a height-weighted additive sum. Each group has cost at most 2. If a path has \(J\) groups, each starting at height at least \(H\le m\), \(2^H\ge8J+2\) suffices for the round. The computation is deterministic and gives an explicit way to satisfy the pointwise seventh-pass obligation once the path height is controlled. |
| **Exact-front threshold witness** | The constructed tapes \(L^m x O L^{m-1}I O^r I O R\), \(m\ge2\), require \(2^{r-m+2}+1\) visits at \(x\) for \(r\ge m-1\) in this token representation. At \(r=2m-3\) the budget \(2^m\) suffices; at \(r=2m-2\) it falls short by one. \(R\) can contain arbitrarily many periods. Hence a front of the proved form and a remote periodic tail alone do not establish the seventh-pass hypothesis. These tapes are constructed. |

The contribution claim is limited to the explicit derivations and obstruction above, relative to the pinned Explorer materials. In particular its closing theorem and the original fuel recurrences are prior work. The remaining induction must control the height of newly reached cuts or prove preservation and accessibility of a protected periodic layer. The bounded check of the actual orbit does not establish that induction.

## Reproduce

Run from this directory with Python 3.12+ and assertions enabled.

~~~sh
python -B rounds.py --rounds 128 --length 8 --leading 13
python -B check_heights.py
python -B check_potential.py
~~~

The independent code checks four raw round returns through 147,822 transitions, extends the exact token model to round 128, and checks 30,072 two-round cuts. The synthetic cases are separately labelled. The proofs of the new lemmas are written mathematics. Explorer's corresponding nine Lean source files were compiled against the official Lean 4.34.0 release as a separate environment check. [Run log](verification.txt)
