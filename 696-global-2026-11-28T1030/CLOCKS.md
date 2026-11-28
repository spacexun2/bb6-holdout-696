# #696 — Arithmetic at consecutive right-wall resets

## Scope

Consider a bulk residue block with stable neighbor identities in an ordinary oriented interval. The block survives, no fresh-edge correction or token writes into it, and its right endpoint stays fixed between the two right contacts. Use exponents increasing to the left in lane positions, and work over $\mathbb F_2$. Write $U=1+X$. A complete passage multiplies by $U$. A left cut erases exactly the highest monomial. At a shared wall the left block retreats $r$ lane positions and the right block replaces its erased leading hole at spacing $s$. A physical type-one gap of $1+3b$ has clock $b$.

The first right contact has written a root word $J$, with span $n_0=1+\deg J$, and has started right clock $B$. Until the next right contact exactly $B$ complete passages of this block occur, interspersed with any number of ordinary left cuts. At a left cut of this block use $(a_i,r_i,s_i)$ for full-passage age since the root, retreat of the left predecessor, and own leading replacement spacing. Put $P_i=r_i+s_i$. A completed left cut starts left clock $P_i$, and the next left cut, if it occurs before the next right contact, has age $a_{i+1}=a_i+P_i$. The targeted ordinary preparation is a packed block at the next right contact with preceding gap four. It can produce the single-hole right block whose later consumption changes orientation. The underlying geometry and elementary exact updates are from 696-11 and 696-49. [Raw ordinary orientation law](../696-campaign-2026-11-28T0015/ORIENTATION.md) · [Earlier clock ledger](../696-campaign-2026-11-28T0630/LINEAGE.md)

## A protected right prefix predicts the next retreat

Let $d_i$ denote the degree just before the $i$th left cut. The first is $d_1=\deg J+a_1$. A left clip subtracts $s_i$ from the degree, and the next $P_i$ complete passages add $P_i$. Consequently

$$d_{i+1}=d_i+r_i>d_i.$$

In particular, **no left edit before the next right contact changes any of the first $\deg J$ coefficients**, even when the first edit is immediate. If the first left cut waits for a passage, the entire original span is protected. This monotonicity is within a right-to-right interval with unchanged walls. The right cut ends the interval and re-anchors the word.

Define the infinite comparison word $f_B$ by

$$f_B[i]=[\,i\mathbin{\&}B=0\,].$$

It is the power series $U^{-(B+1)}$ over $\mathbb F_2$. Indeed multiplication by $U$ maps $f_B$ to $f_{B-1}$ for $B>0$, and $f_0$ is the all-one stream. One can see this by splitting the coefficient index and $B$ into low bit and quotient by two. If $B=2b+1$, all odd coefficients are zero and the even coefficients are $f_b$. If $B=2b>0$, both coefficients in each pair are $f_b$, so after multiplication the odd outputs are zero and the even outputs are one sweep of $f_b$. This also proves the formula without assuming a periodic bound. On any finite prefix, multiplication by $U$ is triangular with diagonal one. Thus multiplication by $U^B$ is injective on that prefix. All left edits at larger exponents remain irrelevant to it.

If the first mismatch between $J$ and $f_B$ is at index $j<\deg J$, then the next right contact sees $j$ consecutive holes and a non-hole at coefficient $j$. Its next right retreat is exactly $j$, regardless of all intervening left cuts in the interval. At a contact with preceding gap four the degree is at least $\deg J$: without cuts it is $\deg J+B$, while after the last left cut it is $d-s+(r+s-1)=d+r-1$. Thus a contact with gap four and such a mismatch cannot be packed. Without the gap condition the missing coefficient may lie beyond the block. A packed contact with gap four must agree with $f_B$ across the initial span, except that an immediate first left cut may remove the top coefficient. The same comparison applies to a seed root with a known right clock. [Correction and raw example, 696-80](../LEMMAS.md#696-continuation--manuscript-review)

Lean checks the infinite-stream coefficient formula, injectivity on arbitrary prefixes, all above-prefix edit histories, and the exact first mismatch implication. The mapping from physical left-cut positions to protected exponents is the written geometry above. [Kernel proofs](RootTemplate.lean)

## A binary schedule for every possible packing epoch

Here require $J$ to come from a genuine bulk right reset, so $J(1)=1$. Let $n$ be the span at the putative packed right contact and write $n=P m$ with $m$ odd and $P$ a power of two. Put $S_n=1+X+\cdots+X^{n-1}$. As $S_n=U^{P-1}S_m(X^P)$, its exact $U$-valuation is $P-1$.

### No left cut

There are $B$ uninterrupted passes from an odd root. Packing requires $B=P-1$, so $B+1$ is a single power of two.

### Last left cut after at least one passage

Just before the last left cut, the block is even. Just after it, the block is odd. Each pair of distinct left cuts was separated by at least two passages because every reset has $r_i,s_i\ge1$. If the last left cut is numbered $k$, the following $B-a_k$ passages consume its left clock until that clock equals one. Thus

$$P_k=B-a_k+1=P,\qquad H_k=S_m(X^P),$$

where $H_k$ is the word immediately after the last left cut.

The following one-step descent works for **any** number of preceding left cuts. Suppose $P_i$ is dyadic and $H_i$ is odd and supported on exponents divisible by $P_i$. Before that left cut the word was $H_i+X^{d_i}$, with $d_i=\deg H_i+s_i$. Let $g_i$ be the lowest set bit of $r_i$. Since $r_i+s_i=P_i$ and both summands are positive, the lowest set bits of $r_i,s_i,d_i$ are all $g_i<P_i$. Modulo $U^{P_i}$, the substitution $X=1+U$ makes $H_i$ constant one. The first nonconstant term of $(1+U)^{d_i}$ is $U^{g_i}$. Therefore the pre-cut word has exact $U$-valuation $g_i$ and is supported on the $g_i$-grid.

If the preceding post-left word was odd, the intervening $P_{i-1}$ passages give exactly this valuation, so $P_{i-1}=g_i$. Since $U^{g_i}=1+X^{g_i}$, division preserves the $g_i$-grid. Thus the hypothesis descends to $H_{i-1}$. Residues modulo $g_i$ cannot cancel a whole nonzero component under multiplication by $1+X^{g_i}$. Lean verifies this inverse grid implication on arbitrary finite coefficient masks. [Kernel grid and integer digit statements](DyadicClock.lean)

If the first left cut has positive age, the same argument at that cut gives $a_1=g_1$ from the odd root $J$. This proves the **strictly increasing dyadic itinerary**

$$
a_1<P_1<\cdots<P_k,\qquad
B+1=a_1+P_1+\cdots+P_k,\qquad
\operatorname{lowbit}(r_i)=
\begin{cases}
a_1&i=1,\\
P_{i-1}&i>1.
\end{cases}
$$

Each summand is a power of two. Hence the set bits of $B+1$, in increasing order, determine all the intervals, the number of left cuts and their ages. This filters a whole arbitrary-length history at once. There is no need to search a fixed number of older predecessors.

### The immediate-left exception

If the first left cut is at age zero, the edited root $H_1$ is even. For two or more left cuts the same descent still gives the chain down through $P_2$. At the cut numbered two it gives $P_1+\nu_U(H_1)=\operatorname{lowbit}(r_2)<P_2$. Therefore $P_1$ is a positive remainder below $P_2$, the higher part of $B+1$ is the strictly increasing dyadic sum through $P_k$, and the first inter-cut separation is strictly **less** than the corresponding valuation. With just the immediate left cut, $P_1=B+1$ and the valuation of the packed span requires $P>P_1$. This includes the private witness in 696-55, so an unconditional root-safety theorem on all oriented inputs would be false.

## Exact ancestry relation for the next root

For a given history, the full word before the right cut is

$$W=U^BJ+\sum_i U^{B-a_i}X^{d_i}.$$

At a packed contact with preceding gap four, $d_k=n-r_k$ and $d_i=n-\sum_{j=i}^k r_j$. This follows from the monotone relation for the degrees above and the last reset condition. The equation $W=S_n$ is the remaining exact coefficient test when a schedule passes the clock constraints.

Write $E=J+f_B$ for the full right-anchored discrepancy series. If the next right cut retreats $r$, its succeeding block word satisfies

$$
J_{\rm next}=X^{-r}
\left(U^{B+1}E+\sum_i U^{B+1-a_i}X^{d_i}\right).
$$

Here $U^{B+1}f_B=1$, cancelling the ordinary right cut's extra constant. The new clock is $B_{\rm next}=r+s_{\rm next}$, where $s_{\rm next}$ is read from the next hole of the actual right neighbor at the cut. This is a starting point for a reachable inductive description of discrepancies over successive resets. It still depends on the two adjacent words and their clip histories. No autonomous integer orbit or number-theoretic hitting reduction is established.
