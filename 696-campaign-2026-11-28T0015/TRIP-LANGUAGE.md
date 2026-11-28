# #696 — Exact trip grammar and the source of new token chains

The machine is `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`, with the undefined transition at F reading 0. A trip starts in A on a fresh blank just left of the written tape. Coordinates increase to the right. These statements are specific to #696. Rule 102 and the finite-window data are separate from the argument below.

Explorer already proves ordinary runs, covered token runs, the ordinary/token cellular-automaton trips, and that a token with no exit before a bad wall halts. The contribution here is to compose the raw blocks using only a one-atom lookahead, then classify which next-trip token chains can be synthesized by a completely ordinary preceding trip. This gives an unbounded family in the *previous* ordinary tape, with a Lean proof of the resulting two trips. [Ordinary trips](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/lean/Trip.lean) · [Token trips](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/lean/Token.lean) · [Previously known wall and gap analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L169-L242)

## The exact forward and backward passes

From A on its starting blank, write 1 and advance to B. At any B atom boundary of the still-unread tape:

| Input | Result of the right pass |
|---|---|
| `O_n = 1^n0`, `n >= 2` | Writes `0^(n-1)11`, then reaches B on the next untouched cell in `3n-3` transitions. For `n>2`, the first B1, D1, A1 advances by one and leaves 0 behind. The last B1, D1, A0 consumes the last three cells. |
| `T = 101` | B1, D0, F1 writes `000` and reaches B on the next untouched cell. |
| `100` | B1, D0 reaches F on 0, where the rule is undefined. |
| `0` | B0 writes 1 and starts the return in C at the preceding cell. This 0 is the delimiter. |

This is a deterministic parsing of the entire forward pass. A finite tape with implicit blank tails supplies a delimiter or a halt after finitely many complete atoms. Consecutive `T` atoms are allowed, as is a `T` immediately before the delimiter. The exact prefix condition for an F entry at absolute cut `P` is that the parser reads some list of complete atoms then `10`, with that 0 at `P-1`. This condition uses the tape at the **start of the trip**. It includes ongoing chains after multiple F1 instructions.

On the return, C or E is on the rightmost rewritten bit of an atom. Define `r=1` for C and `r=0` for E. Reading the overwritten atom from right to left always moves left, with the following result in physical left-to-right order.

| Atom | Output | State on its left |
|---|---|---|
| `O_2` | `11r` | C |
| `O_n`, `n >= 3` | `1^(n-3)011r` | E |
| `T` | `11(1-r)` | E |

The rightmost atom receives C. In all other cases its `r` is 1 iff the next atom is `O_2`. The old marker 1 at the start becomes 1 iff the first atom is `O_2` or there are no atoms. The delimiter remains 1. All cells to its right remain unchanged. The last transition leaves A at the preceding fresh blank. A complete trip through any mixture of these atoms and a delimiter has this rule. Every raw step of the return moves left and has state different from F. The first visits within an ordinary run are B at the first cell, D at the second and A from the third cell through its closing zero. [Trip proof](TripTransducer.lean) · [Return safety](ReturnSafety.lean) · [First visits](ForwardVisits.lean)

The two parse outcomes are exhaustive for every finite input with an implicit blank right tail. The proof pads by two explicit blanks, then uses a binary tape key to prove that padding leaves all physical transitions and positions unchanged. The same file gives the raw nonhalting interface: an invariant of safe positive-length returns implies arbitrarily long defined raw prefixes. [Parser completeness](TapeParse.lean) · [Blank-padding equivalence and proof interface](TapeEquiv.lean)

## The left edge

Every completed trip therefore presents either a 0 or `11` to the first B of the next trip. A 0 is a forced three-step trip, which changes it and the fresh marker to `11`; after that, the next first B receives `11` and reads an ordinary first run. In particular no F is reached at offsets 0–5 counted from the fresh blank in any trip following a completed trip. For a nontrivial next trip the first atom consumes at least three cells from offset 1, and any first F after it needs two further transitions to the right. This is a geometric bound. It does not reach all isolated ones in the left portion of the tape. For example it does not cover an isolated 1 from the second atom.

An `O_4` at the very first atom writes `0 | 1011r` starting at the old marker, creating an isolated 1 at the second position. The compulsory blip changes the left 0 to 1 before that bit can start a token chain. This protection does not require any restriction on the remaining atoms.

## The ordinary-source pattern `4 5* 3`

Assume a completed trip from the moving left edge was **ordinary**, so its atoms are all `O_n`. Consider the next trip with a nonempty right pass; a compulsory blip, if any, alters only the left marker. In the region rewritten by the ordinary trip, a new F episode can start only at the first bit of an interior `O_4` output. Indeed, each atom has a final pair `11`, its optional final 1 is adjacent to that pair, and its leading run of 1s has length exactly one only in `O_4`. The first atom is protected by the left marker or blip. The old delimiter and the last two cells before it all become 1 (if the ordinary trip has at least one atom), so a new episode originating inside the rewritten portion cannot continue past that delimiter: it would have to traverse `111` while still following repeated `110`. An empty ordinary trip creates only the two left 1s.

Here an episode begins when B first sees `10` at the start of a length-one run, and continues in token mode whenever F1, B1, D0 takes it three cells right to F. F0 halts. F1 followed by B0 ends the forward pass. F1, B1, D1 resolves the token into ordinary control. These cases exhaust the raw instructions.

Starting from an interior `O_4`, the output is `10 11r`. The first F reads the first 1 in `11r`. If the following atom is `O_2` or absent, `r=1` and the token resolves there. Otherwise `r=0`, and the next F is at the following atom's first bit. For that arrival:

| Following atom | Event |
|---|---|
| `O_3` | Starts with 0, so halts at once. |
| `O_4` | Starts with `10`, so F1 then B0 turns back safely. |
| `O_5` | Starts with `110`, then presents another `11r`. The episode continues iff the subsequent atom is long. |
| `O_n`, `n >= 6` | Starts with at least `111`, so the token resolves. |

Hence a halt **from one of these new internal episodes** requires `O_4 (O_5)^k O_3` in the old ordinary tape, and this pattern halts whenever the new right pass actually starts its episode at that `O_4`. Other patterns may stop the sweep earlier. For a specified cut, the candidate F positions in the episode advance by exactly three each time. This converts the needed right-entrance guard into an explicit old run-length constraint for this case. A previous trip with live token atoms, and portions of the tape that the old trip never wrote, require separate control.

In terms of gaps between old zeros, `4 5* 3` means `5 6* 4`: the bounding zeros are on a common residue class modulo 3, and the intervening zeros are in a second residue class with spacing 6. This description keeps the statement about #696 separate from the Rule 102 lemmas about a single lane.

## Wide synthetic counterexamples

For every `m,k >= 0`, consider the synthetic tape starting in A on a blank with blank support to the left and the following atom list to the right:

```text
(O_2)^(m+1)  O_4  (O_5)^k  O_3  rest  0  tail
```

The parameters delay the token arbitrarily far from the new left edge and let it traverse arbitrarily many `110` blocks. The remainder `rest` and untouched `tail` are arbitrary, and the whole old trip is ordinary when `rest` is ordinary. The first trip returns safely. The next starts with an ordinary run of length `3(m+1)`. Its remaining prefix is `10 (110)^(2k+1) 0`, which equals `(101)^(2k+1) 100`. It therefore halts on that very next trip. Lean proves this for all parameters and tails from the original raw transition semantics. The smallest illustrative case is `O_2 O_4 O_3`. No member of this family is claimed reachable from the actual all-blank start. [Lean obstruction theorem](OrdinaryObstruction.lean)

This rules out induction from merely having completed an ordinary trip, even with an arbitrarily long ordinary prefix. It also supplies a sharper target than asking for the full tape: prove that candidate wall pairs of lengths `5 6* 4` cannot be both synthesized and reached by the next sweep, while separately treating pre-existing token episodes and near-cut cases.

