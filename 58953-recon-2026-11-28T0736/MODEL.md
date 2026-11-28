# #58953 reservoir generation and the obstruction to a local closure

## Scope and public results

Shawn index 58953 is line 215 of the 2026-10-30 holdout snapshot. Its table is `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`. It starts the Pascal main table in E, with relabeled states. The main table's A start is a different orbit. The last machine-directory revisions checked were `8637c7ac9d3d35cf5d182fd79024213d4a3d69fe` for this E start and `e191b28ebcbb59a046ca13755a2afe809ca186bd` for the main table. Neither revision supplies an unconditional blank-run decision for this start.

The E-start `Start.lean` proves the first turn at raw step 48 and `not_halts_of_arun`. If all iterations of `astep` are defined from the specified state, the machine does not halt. `window_W3` proves two safe list steps to a plain or witnessed state for a crossing end with the effective near word `101000000` and clean far part. `eo_W1_fails` provides the shorter private failing list input. The main-table directory has later results on clean near parts, witnesses, and right-tip retention. Its README also reports a 200-million-list-step experiment on the **other** start, with no list failure. The main-table experiments on altered far words and earlier safe epochs explicitly leave long-term closure open. [E-start account](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/8637c7ac9d3d35cf5d182fd79024213d4a3d69fe/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md) · [E-start reduction](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/8637c7ac9d3d35cf5d182fd79024213d4a3d69fe/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/lean/Start.lean) · [Main table](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/e191b28ebcbb59a046ca13755a2afe809ca186bd/holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md)

## What the list states remember

Use a two-cell letter bit 0 for `a` (two physical ones). Letter bit 1 is `b` on the left and `c` on the right. The near and far words are listed from the turning head outward. The frozen word is the untouched right-hand list. A separate bit $p$ records the left prefix.

| State | Meaning |
| --- | --- |
| `T(W,p,S,r)` | An ordinary turn with near zone $W$, frozen word $S$, and optional right-end one $r$. |
| `T2(N,O,p,S,r)` | A crossing turn with a lone physical one separating near zone $N$ from far part $O$. |
| `EO(W,Z,p)` | The head is on the last one. There is no frozen word, and $Z$ is the optional far part. Its next list scan uses the blank-end flag. |

In a plain step, the left scan produces the successive XOR parities of $W$ initialized at one. The right scan reads these in reverse order and keeps parity initialized at zero. It stops at the first 0 read at parity one. A `T` step adds one letter before its old frozen word, while `EO` has no such letter. If the right scan exhausts the input at even parity and on a blank end in a plain step, the entire newly written zone becomes the far part of a crossing. That new crossing begins with empty near and frozen words and a right-end one.

Within a crossing, initial `a` letters of $O$ pass into $N$ because they commute with the lone one. If no `b` remains the words rejoin into a plain state. Otherwise an odd left bounce turns at that first `b` and removes it from the far word. An even left bounce traverses the clean far word and performs running XOR at four-cell-letter scale. Here clean means a run of initial `a` letters followed by pairs `b a` or `a a`. The clean-far theorem excludes the far sweep's failure. The other failure is a completed even right scan reaching the blank end during a crossing. A frozen witness, a 0 then an odd 1-run followed by a zero or the list end, prevents that outcome. A crossing retaining $r=1$ avoids this failure. It can still reach `EO` with a far part, making the next step use $r=0$. [Published list machine](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/8637c7ac9d3d35cf5d182fd79024213d4a3d69fe/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/lean/End.lean) · [Published witness theorem](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/8637c7ac9d3d35cf5d182fd79024213d4a3d69fe/holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/lean/Race.lean)

## Exact image at the end of one plain growth step

Let $Z$ be a desired freshly born far word from a plain `EO`, indexed nearest-first. The right scan begins by reading an added 0 from the left end, so the farthest coefficient of $Z$ is 0. Even completion makes its nearest coefficient 0. An uninterrupted right scan forbids consecutive odd output parities, so $Z$ has no adjacent letter bits 1. Conversely these conditions suffice for such a growth output. Let $Y_j=Z_j\mathbin{\oplus}Z_{j+1}$. The left-zone predecessor is uniquely recovered by

$$
W_0=1\oplus Y_0,\qquad W_j=Y_{j-1}\oplus Y_j \quad (j>0).
$$

The parity sequences reconstruct both sweeps exactly. Reading the differences of adjacent right output parities recovers the right scan's input, and doing the same on the left reconstructs $W$. The support prefix is free and toggles by the last parity of the left scan. In particular, any clean $Z$ with at least one leading 0 satisfies these output conditions. Thus being in the exact one-step image depends on no stronger tail constraint. [Kernel parity inversion and concrete words](BirthImage.lean)

There is a sharp first-bounce criterion from an empty-near clean birth with $r=1$. If there are $m$ leading zero letters before the first 1, the left sweep transfers them to the near side and consumes the first far wall in the odd branch. The right scan then reads $m+1$ consecutive ones. Even $m$ immediately gives an `EO` with a far part. Odd $m$ rebuilds the right end with $r=1$. The special case where no far wall exists simply rejoins the plain zone. This test says nothing about later bounces. In particular, the observed case $m=3$ passes this first test, while the following example can lose the tip later.

## A failure of the birth and tip candidate

The candidate was to allow ordinary growth states, and to certify a crossing by a clean far word in the growth image, an initial right-end one, and a short boundary class including the first and last seven birth letters. The suggested witness rule would resume in the cases matching existing windows. This class does not close even if entry is required to come from an earlier valid ordinary turn.

| Case | Ordinary `T` zone, empty frozen word, `r=1` | Plain `EO` zone | New clean far word |
| --- | --- | --- | --- |
| List model becomes undefined | `00101010001000000010` | `1010001000001010101000` | `00010100000001000100000` |
| This crossing exits | `00101010100010100010` | `1010001000101000101000` | `00010100000100000100000` |

Both starts have prefix bit 0. Both plain `EO` words have exact length 22, first seven bits `1010001`, last seven bits `0101000` and weight seven. Their far words have weight four and three leading zero letters. Both execute the genuine no-turn growth step and receive $r=1$. The second crossing leaves the far phase after five steps. The first reaches `EO` inside the crossing at indices 5 and 10, becoming undefined at the step from index 10. One million extra **raw** steps from that private plain `EO` had no halt. The conclusion is failure of closure under the published partial list map, with no assertion of raw halting or blank-run reachability. The two growth images have Lean checks. The subsequent crossing outcomes come from the independent bounded replay. [Search and replay](pascal_replay.cpp) · [Matched traces](matched-births.log)

The exhaustive check within 14 far body bits used 16,383 private clean births for each of 1, 2 and 3 leading zero letters. Their respective numbers of undefined crossings were 183, 639 and 540. These counts test those private input classes only. [Bounded private enumeration](private14.log)

## The isolated-zero conjecture at two time scales

At an encoded turn the two-cell letters themselves separate zeros. The separator and the head each contribute a physical one. Thus all valid list states have isolated internal zeros at these snapshots, including the private inputs to the undefined list step. A candidate on all **raw** configurations has a direct counterexample on the actual blank run. At step 16 the head is A at cell 2 and cells −3 through 4 are `11110011`. At step 66, after the list anchor, A is at cell −2 and cells −6 through 7 are `11100101011111`. Both words contain a zero pair between ones. The snapshots are kernel-checked from the independent raw transition table. This leaves open a more specific, phase-sensitive turn invariant. [Raw checks](InteriorZeros.lean)
