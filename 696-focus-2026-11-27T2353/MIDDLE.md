# Holdout #696 — The linear sweep and its moving boundary

This note separates the part that evolves by Rule 102 from the places where a trip changes the update. The new algebraic lemma is for a whole, untruncated lane. The arithmetic on actual finite gaps with a fixed defect, periodicity modulo a power of two, and the token jump map already appear in Explorer. [Pinned sweep and gap analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L102-L242)

## 1. When a whole lane can first become all y

Use `x = 111` and `y = 110`. On one lane (every third physical cell), represent holes by a polynomial over the two-element field. The exponent increases to the left. Remove the monomial for the position of the rightmost hole, so the polynomial `G` has constant coefficient 1. Assume the **entire finite support** is subjected to `U = 1 + X` each time, with no cut, injected hole or change of lane. Zeros outside the support are polynomial zeros, meaning no hole. After `a` such sweeps the polynomial is `U^a G`.

Write `G = U^v H`, with `H(1) = 1`. A nonempty contiguous run of `n` holes is the polynomial `S_n = 1 + X + ... + X^(n-1)`. Write `n = 2^b m` with `m` odd. In characteristic two,

```text
U S_n = 1 + X^n = (1 + X^m)^(2^b) = U^(2^b) S_m^(2^b).
```

Since `S_m(1) = 1`, equality to `S_n` holds exactly when both conditions hold.

- `v + a = 2^b - 1`.
- `H = S_m(X^(2^b))`.

Thus the number of uninterrupted sweeps `a` cannot exceed `2^b - 1`. If `H = 1`, the only possible ages are `2^b - 1 - v >= 0`, with `n = 2^b). If `H` is nonconstant, its smallest positive exponent with coefficient 1 must be `2^b`, because the next term of `S_m(X^(2^b))` is at that exponent. This fixes `b`, then the degree fixes `m`, and there is **at most one** candidate age. Check the entire `H` against the sparse sum to accept it. This is a complete finite test for this isolated interval. For example, `G = 1 + X² + X⁴` has `v = 0` and only the candidate age 1, when its image fills all six positions. For `G = 1` the ages are 0, 1, 3, 7, and so on.

This test applies to the actual machine only while the full support evolves without an edit. A left-wall turn can delete the first hole. A right-wall turn can delete the last hole after multiplication. A live token can flip cells, and a wall can change which lane belongs to the segment. A clipped `S_n` can arise from a much larger noncontiguous support, so the one-candidate result cannot be applied to an arbitrary run cut out of a tape row. Explorer's fixed-gap quotient is the relevant result for such a truncated interval. [Pinned wall and turn analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L246-L302)

## 2. The exact source term on ordinary trips

Let `c_t(p)` be the physical bit at absolute coordinate `p` at the start of completed trip `t` and put `z_t(p) = 1 xor c_t(p)`. Define

```text
(Lz)(p) = z(p) xor z(p+3)
e_t(p) = z_(t+1)(p) xor (L z_t)(p).
```

Here `e_t` is the change needed to turn a full linear update into the actual trip. This definition works for every completed trip. On an ordinary trip, let `l` be the starting left edge and `Q` the first `00` position. The existing rule updates `l..Q` using a virtual `110` at `Q+1..Q+3`, sets `c_(t+1)(Q+1) = 1`, and keeps all cells outside the written interval. Consequently the source term has this exact description on ordinary trips.

| Position | Source bit |
|---|---|
| `p < l` or `p > Q+1` | `z_t(p+3)` |
| `l <= p <= Q-3` | `0` |
| `max(l,Q-2) <= p <= Q` | actual hole bit at `p+3` XOR the corresponding hole bit of the virtual `001` |
| `p = Q+1` | `z_t(Q+1) xor z_t(Q+4)` |

The middle rows can be empty on a short trip. On a successful token trip Explorer's filled-tape rule gives an additional pair of flips for each crossed token chain under its stated hypotheses. A turn still limits the updated interval. This makes the precise dependency visible: evaluating the source term requires the current turn coordinate and, when present, the token-chain endpoints. [Pinned Rule 102 and token proofs](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L246-L282)

### Bounded tests

`python -B check_linear.py` exhaustively checks 1,024 odd masks shorter than 12 bits at ages 0–64 against direct XOR iteration. It also executes the original transition table from blank through the end of trip 3500, at step 6,928,470, and checks the ordinary trip formula on 3,450 starting snapshots under its guard, totaling 2,245,984 updated cells through the first `00`. The five observed middle-turn candidates reproduce Explorer's trip list. The detection uses the all-y run, a preceding wall of length three, and Explorer's convention that the wall must be over 20 cells from the left edge. It is a candidate test. The finite run does not justify eventual absence.

| Trip starting at | Starting step | Run length (words) | Distance of turn from rightmost visited cell |
|---:|---:|---:|---:|
| 92 | 7,151 | 4 | 37 |
| 108 | 9,477 | 4 | 24 |
| 1904 | 2,116,329 | 8 | 129 |
| 2608 | 3,912,497 | 4 | 116 |
| 3403 | 6,525,956 | 8 | 94 |

At the start of trips 2113 and 2114 (steps 2,594,120 and 2,594,123), the right window is **the same phase 0** and the rightmost visited coordinate is **115** in both. At the same absolute cell `p = -395`, the source bit of the following trip is 1 and 0 respectively. The turns are respectively 0 and 1,864 cells from their starting left edges. The 12-phase suffix state, even with its absolute position, is insufficient to determine the update source in the middle. This pair does not rule out a richer finite-state description.

## 3. What a Walnut approach must construct

For any prefix of completed trips, exact iteration gives

```text
z_t = L^t z_0 xor XOR over 0 <= s < t of L^(t-1-s) e_s.
```

By the binomial formula mod 2, `L^a g(p)` is the XOR over positions `p+3j` with `0 <= j <= a` and the 1-bits of `j` contained in those of `a`. This is the Lucas part already developed upstream. [Pinned Lucas analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L102-L126)

For a total trip array and a base-2 automatic initial row, the full tape-bit relation is base-2 automatic **if and only if** the source-bit relation `(s,p) -> e_s(p)` is base-2 automatic. Signed coordinates may be encoded with a sign and magnitude.

- Necessity follows from closure under XOR and the fixed shifts `(s,p) -> (s+1,p)` and `(s,p) -> (s,p+3)`.
- For sufficiency, recognize the synchronized tuples `(t,p,s,j)` with `s<t`, `j` bitwise contained in `t-1-s`, and `e_s(p+3j)=1`. Addition, order, multiplication by 3, bit containment and the assumed source relation all have finite automata. Over each digit of `(t,p)`, propagate a vector of counts mod 2 for automaton states, summing the transitions over the guessed digits of `(s,j)`. The accepted parity is then a deterministic finite-state output. Canonical padded inputs count each pair once, because both `s` and `j` are bounded by `t` and fit in those synchronized digits. The same argument treats the initial-row term.

This is a conditional construction. For a proof of nonhalting using it, one could independently supply a total proposed time-space array and certify that it has the correct blank row, follows the trip rules, and contains no halt. Given such a tape relation, the first `00` from the left, a `111` wall, a nonempty sequence of `110` words and its endpoint, and the right-window phase can each be expressed by first-order position predicates with addition and order. Walnut can test those predicates once there is an automaton for the tape or source relation. Taking the least `00` is first-order **on a known row**. The next row depends on that least position, so this does not construct an automaton for all rows. The pair of observed trips above rules out feeding Walnut with just the right phase as the global source. [Walnut theorem prover](https://github.com/Walnut-Theorem-Prover/Walnut)

A concrete next target is a finite description of the first-`00` schedule and token edits on the dependency cones of candidate segments. It need not describe the rest of the tape. The remaining checks are that no token reads a 0 in F to the left of the cut, and that no token reaches the cut in phases 3, 5, 7, or 11 while the certificate is being maintained. Merely proving that all-y segments are rare leaves those checks open. No stochastic assumption is needed for the results above, and no reduction of the unanswered question to hitting a prescribed power or residue has been established.

