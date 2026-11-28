# #696 — Two-wall clocks for a bulk all-y turn

An ordinary trip that passes both walls of a one-lane segment shrinks both wall gaps by exactly three cells. Their difference is invariant until a cut, a marker replacement, or an interfering token write. Thus a segment can end in an all-`y` right turn behind `111` only when its two initial gaps differ by three. The right gap fixes the number of passes to test. The initial segment then has to equal one explicit polynomial. The criterion avoids resolving the timing of shallow trips between passes.

Here a *candidate* means the shape `0 111 (110)^n 0`, with the final `00` the first `00` from the left. This is the bulk precursor analyzed upstream. The candidate test alone does not determine whether a later token in F halts or reaches the 100-cell window. [Explorer at 51eea2e, wall words and the remaining question](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L289-L303)

## 1. Rule 102 algebra

Write $X$ for one lane position to the left, $U=1+X$, and work over $\mathbf F_2[X]$. The segment is a nonzero polynomial $G$ whose exponent zero is the rightmost hole. In particular $G(0)=1$. A full pass gives $UG$. An all-`y` segment of length $n$ has $S_n(X)=1+X+\cdots+X^{n-1}$. If $n=Pm$, with $P=2^{v_2(n)}$ and $m$ odd, the telescoping identity and the Frobenius identity give

```text
U S_n = 1 + X^n = U^P S_m(X^P),
S_n = U^(P-1) S_m(X^P),       S_m(1) = 1.
```

Thus, after $s$ full passes from $G$, the endpoint span is $n=1+\deg G+s$. Every position in that span is a hole exactly when $s<P$ and

```text
G = U^(P-1-s) S_m(X^P).
```

This uses cancellation in the polynomial ring. It is the untruncated single-lane test from [MIDDLE.md](../../696-focus-2026-11-27T2353/MIDDLE.md) with the initial word written explicitly. The wall geometry below fixes the age $s$ and identifies which clips actually matter. Explorer already describes full passes and the two endpoint deletions. Its fixed-gap test modulo $X^k$ is a separate setting, with a pinned defect and a prescribed gap length. [Pinned fixed-gap calculation](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L102-L129)

## 2. #696 connects the two clocks

Take an ordinary #696 trip starting at the blank leftmost cell $\ell$ in A. In its input row let $Q$ be the first `00`, with no `010` in cells $\ell$ through $Q$. Write $z(p)=1$ for a hole, that is, a physical tape zero. In hole bits, the pinned ordinary-trip rule is equivalent to the following for all $p\ge \ell$, with brackets denoting bits.

```text
z'(p) = z(p) xor ([p+3 <= Q] z(p+3)) xor [p=Q] xor [p=Q+1].
```

Indeed the virtual `110` at $Q+1,Q+2,Q+3$ freezes $Q-2,Q-1$ and flips the hole at $Q$. The write at $Q+1$ clears its old hole. The rest follows directly from the ordinary rule. This is where the #696 trip hypotheses enter. [Pinned ordinary-trip rule](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L247-L276)

In the ordered list of holes, take a maximal nonempty block of one residue mod 3, with endpoints $a\le b$. Its immediate neighboring holes $\alpha<a$ and $\beta>b$ have a different residue from the block. Assume $\alpha\ge\ell$. Put $D_L=a-\alpha$ and $D_R=\beta-b$.

| First `00` on an ordinary trip | Exact effect on the block |
| --- | --- |
| $Q<a-1$ | The block and $\beta$ stay fixed. The left marker $\alpha$ stays fixed unless $Q=\alpha-1$, which erases it. Count this marker erasure as an epoch boundary. |
| $Q=a-1$ | Clears the leftmost hole and its preceding marker. In the old coordinates, $G$ loses $X^{\deg G}$. |
| $Q=b$ | Clears $b$ and $\beta=b+1$. Inside the block and its three-cell extension to the left, the output is $UG+1$ in the old coordinates. The next right marker must be identified again. |
| $Q>b$ | The block becomes $UG$, with $a'=a-3$ and $b'=b$. Its neighboring markers are exactly $\alpha'=\alpha$ and $\beta'=\beta-3$. |

The case $a\le Q<b$ is impossible because both holes of such a pair would have to lie in a block of one residue. When $Q\ge b$ one has $D_L\ge4$. A gap of one would be an earlier `00`, a gap of two would create an isolated one before $Q$, and a gap of three would violate maximality. The input at $a-3,\ldots,a-1$ has no holes, and the hole at $a$ contributes the only shifted hole in those three positions. For a full pass, $Q\ge\beta$, since $Q$ is a hole to the right of $b$. The same exclusion gives $\beta-b\ge4$. The old position $\beta-3$ has no hole and receives exactly the shifted hole from $\beta$. Every position strictly between $b$ and $\beta-3$, and its input three cells right, lies in the hole-free gap $(b,\beta)$. Likewise every position strictly between $\alpha$ and $a-3$, and its input three cells right, lies in $(\alpha,a)$. The position $\alpha+3<a$ has no hole, so $\alpha$ stays and remains the immediate left marker. For a shallow trip, the hole $Q<a-1$ must be at or left of $\alpha$. The case $Q=\alpha$ would require another hole at $\alpha+1<a$, which contradicts the definition of $\alpha$. Only $Q=\alpha-1$ can then clear $\alpha$.

**Two-wall clock lemma.** Start on any row with $(G,D_L,D_R)$. Until the tracked block is cut, a marker is erased or replaced, or the ordinary update stops applying, delete the shallow trips from its schedule. With $s$ full passes completed the exact state is as follows.

```text
left gap  = D_L - 3s
right gap = D_R - 3s
block     = U^s G.
```

A next ordinary trip that reaches the block can be a right turn behind `111` only if the two equations below hold.

```text
D_L - D_R = 3,          D_R = 1 + 3s.
```

At that age, the two gap equalities give the wall shape, and Section 1 gives the exact test for all-`y`. Conversely, if the gap equalities and the word test hold and the ordinary sweep reaches the block on that row, it turns at $b$ in the candidate shape. A `00` further left can still defer that visit or end the epoch. In particular, if the two initial gaps fail either the difference or the right-gap congruence, no candidate can occur within this epoch regardless of the internal word.

## 3. Exact test after a right cut

Suppose an ordinary right cut occurs at old $b$, its input word is $G$, and the initial left gap is $D_L$. Let $R>b+1$ be the first hole surviving on the right after the cut, and suppose it has a different residue from the surviving block. Suppose the next right turn on that block occurs in an ordinary epoch with the same left marker, no intervening left cut or marker reset, and $s$ full passes. Let $r\ge1$ be the number of consecutive holes of $G$ from its right end. In $UG+1$, positive coefficients are successive differences of the coefficients of $G$. The first nonzero one is at $r$. Immediately after the cut the new rightmost hole is $b-3r$, and the leftmost is $a-3$.

The word at the next right turn is, in the old coordinates, $U^s(UG+1)$. The clipped factor $UG+1$ evaluates to $1$ at $X=1$, so the exact $U$-valuation is $s$. For an all-`y` candidate of length $n=Pm$, the valuation of $X^r S_n$ is $P-1$. Therefore $s=P-1$. The clock equalities and cancellation give the following necessary conditions, which are also sufficient given the ordinary epoch and its next right turn.

```text
s = P - 1,           D_L = 4 + 3P,           R - b = 3(P-r) - 2,
G = (1 + X^r S_m(X^P)) / U.
```

The right-gap equation follows from $R-(b-3r)-3s=1$. Since $R>b+1$, it forces $1\le r\le P-2$. **Every candidate in this class has length divisible by four.** The ancestor word begins with $r$ holes, followed by $m-1$ blocks of length $P$ alternating between no holes and all holes. For $m=1$ the prefix of $r$ holes is the entire ancestor. To derive the word, multiply it by $U$. The initial run contributes endpoints $1+X^r$, and each full block contributes its two endpoints at $r+jP,r+(j+1)P$ for odd $j<m$.

The identity $U^s(UG+1)$, the valuation calculation, and the ancestor quotient apply to any one-lane Rule 102 system with this right-end deletion. The distances, the two clocks, and the connection to the candidate use the stated #696 ordinary-trip guard.

## 4. Reproduction and observed limits

Run from the directory containing this note. The subprocess has a 30-second hard timeout and the blank replay reads the prior own raw interpreter. The script keeps all working data in memory. No Explorer code is used.

```sh
python -B -c "import subprocess, sys; subprocess.run([sys.executable, '-B', 'check_two_walls.py'], check=True, timeout=30)"
```

- The clipped algebra check agrees with direct XOR evolution on 33,792 input-word and age pairs, with 104 positive cases.
- A pair of explicit synthetic tapes, run on the original #696 table, has identical first-`00` positions `0, 60, -48, 56, 62, -51, -6`. In both tapes the old cut is at 0, $\alpha=-43$, $R=4$, $r=2$, and the final block has endpoints $-39,-6$ and a left `111` wall. The old word $G=S_2+X^6 S_4$ gives 12 consecutive holes. Flipping its coefficient at exponent 7 removes final holes $-33$ and $-21$ since $U^4X^7=X^7+X^{11}$. The replay took 1,276 and 1,270 raw transitions. The word test therefore carries information beyond the exact sequence of turns and both wall positions.
- The short blank replay ended at step 6,928,470, with the prior trip numbering. For the finite count, “bulk” means the left marker is more than 20 cells from the current left edge. Of 1,485 observed ordinary bulk right turns, 342 had a left `111` wall and five passed the word test. The table gives the starting row of each forward-tracked two-wall clock. An anchor records a fresh match of both markers and the block, so the replay need not establish where that block first formed.

| Candidate trip | Length $n$ | Clock anchor trip | Initial gaps $(D_L,D_R)$ | Initial hole exponents | Full passes $s$ |
| ---: | ---: | ---: | ---: | --- | ---: |
| 92 | 4 | 84 | (10, 7) | 0, 1 | 2 |
| 108 | 4 | 101 | (7, 4) | 0, 2 | 1 |
| 1904 | 8 | 1858 | (13, 10) | 0, 4 | 3 |
| 2608 | 4 | 2556 | (13, 10) | 0 | 3 |
| 3403 | 8 | 3323 | (19, 16) | 0, 2 | 5 |

All five use the general clock test. The forward replay did not link any of them to a previous right cut under Section 3's uninterrupted-epoch guard.

## Remaining proof obligation

For each new bulk block or reset wall pair on the blank run, supply an invariant for its anchor tuple $(G,D_L,D_R)$. A candidate can only come from a tuple with $D_L-D_R=3$, $D_R=1+3s$, and the explicit word template of Section 1 at that $s$. It suffices to rule out future anchors satisfying all three, or to show that each such epoch is interrupted before the ordinary sweep reaches the predicted turn. The unresolved part is which words enter at a cut, wall-marker loss, merger, or interfering token edit, and whether a matching epoch lasts to the indicated age. The criterion discards shallow turns within a stable epoch. The remaining question is deterministic reachability.

Route B started at about 00:16 SGT on 28 November. The initial budget window was 00:31–00:41 SGT, with 00:41 as the hard stop. This pass stops on the clock lemma, the exact clipped ancestor, and the reproducible limit of geometric scheduling. The campaign stop date remains 4 December.
