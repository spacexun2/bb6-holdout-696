# #696 first handoff of consecutive source cohorts

The statement concerns an ordinary, oriented prefix of the canonical source after the first guarded row 1034. Both tracked blocks are descendants of consecutive row-1031 companion births. They reach the indicated contacts with the same ordered neighbor identities. Leading removal is allowed in the explicit cases below. The fresh left marker stays out of the rewrite at these two young blocks. A raw token that changes one of them, a first orientation failure earlier in the prefix, or a break in the canonical source guard stops the argument. See [the source and lineage assumptions](LINEAGE.md).

## Residence of one cohort

After the second companion clip, at row 1031, set the current cut equal to physical coordinate zero. The new cohort $G$ has rightmost hole 35, leftmost hole $-1$, and complete word `0x11cb`. The previously exported left block ends at $-2$. Thus a wait begins with an adjacent left wall. If the prefix stays ordinary and that predecessor survives, the first visible pulse has to wait for the fold at this wall. Full passes of the predecessor do not move its rightmost hole toward $G$. Only its right cut moves that endpoint, and that motion is to the left. If the leading end loses the predecessor before the wall is folded, $G$ has no left predecessor. Keeping the same labels, the only way for an exterior-only wait to edit $G$ is a left cut.

The 31 visible pulses, numbered 0 through 30 starting from row 1031, have the following right clips of $G$. Every other pulse passes it in full. Every pulse passes its exterior predecessor in full if it still exists. The Lean source check reads the rows from the previous guarded certificate. The row-1025 check uses its separate three-cell exterior closure.

| Pulse age | Source row | Old rightmost hole | Retreat in lane positions |
| ---: | ---: | ---: | ---: |
| 3 | 1034 | 35 | 1 |
| 8 | 1008 | 32 | 1 |
| 12 | 1012 | 29 | 1 |
| 15 | 1015 | 26 | 1 |
| 18 | 1018 | 23 | 1 |
| 21 | 1021 | 20 | 2 |
| 25 | 1025 | 14 | 4 |

If $G$ were packed at any one of these seven right clips, its span would equal that row's prescribed retreat $r$. A preceding gap of four would require the old left neighbor at $h-3(r-1)-4$. The seven bounds in Lean put this coordinate strictly right of $-2$, while the surviving neighbor ends at or left of $-2$. This excludes the seven packed preparations with preceding gap four. A singleton born at one of these cuts has a preceding gap of at least seven before the cut and at least four immediately afterward, since the old leftmost hole advances three cells left. A later full pass splits it before it can be consumed from the left. Before age 25, its right endpoint stays inside the current cut. At age 25 the cohort exits to endpoint $+2$ with the cut at $+4$. Five more visible pulses pass it before the next row 1031 creates a young right neighbor with first hole $+3$. This fixes $G$'s first shared-wall contact with that neighbor. [Finite source check](CohortCertificate.lean#L76)

## One necessary history for a packed first shared fold

Suppose at this first shared wall that $G$ is packed and its preceding gap is four. If a further left clip has intervened after age 30, its left wall has reset to at least seven. No further full passage occurs between age 30 and this first wall. Thus the proposed gap four must already hold immediately after pulse 30. A vanished predecessor cannot yield gap four.

In the preceding 31 waits, at most one fold can left-clip $G$ per wait. After the first such clip the surviving same wall opens to a gap of at least seven, and closing it again would require a complete passage of $G$. Its old leftmost hole at that clip is at $E+1$, where $E$ is the predecessor's previous rightmost hole. The old $E$ is at most $-2$ and must exceed the new $E$ by a positive multiple of three. The erased hole is outside the current cut. Before a visible pulse the two holes cannot still be adjacent, so the pre-pulse preceding gap is at least four.

These constraints give an exact test of necessity by bounded inversion. Given the post-pulse word $Y$, the intermediate word before a full pulse is $Y/U$. Before a right clip it is $(X^rY+1)/U$. Reject nonintegral quotients, words above the span bound, disagreements with the visible coefficients or the row-1025 halo, and impossible pre-pulse gaps. Then either keep this word or restore its one possible highest erased monomial for each geometrically allowed older predecessor coordinate. At the start require $(W,E)=(\texttt{0x11cb},-2)$. The final span is at most $13+31-11=33$. The Lean implication from every realized history to the inverse enumeration verifies that this operation cannot discard an admissible candidate.

Across the 33 proposed spans, the only survivor has span **16**, first hole $-43$, predecessor endpoint $-47$, and the following required predecessor retreats. The independent Python enumeration visits 526 intermediate inverse states.

| Age | 0 | 5 | 9 | 11 | 13 | 19 | 22 | 26 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Retreat required | 1 | 1 | 1 | 1 | 4 | 1 | 2 | 4 |

The inverse calculation has exactly one source period of depth. It leaves the predecessor arbitrary until this next step. [Kernel necessity theorem and finite output](CohortCertificate.lean) · [Independent calculation](inverse_certificate.py)

## Why the preceding source cohort cannot supply it

Call the immediate predecessor $P$, written in the coordinate system of its **own** row-1031 birth first. At the birth of $G$, it is already at the end of its own 31-pulse residence. The required retreat at age 0 of $G$ is the first shared-wall right clip of $P$.

**Case 1. The earlier predecessor of $P$ survives to its mandatory left clip.** The first outside fold erases $P$'s hole at physical $-1$, changing `0x11cb` to `0x1cb`, and moves its earlier predecessor to at most $-5$. Any subsequent left cut of $P$ can edit only at or left of $-4$. Its 13 lowest original coefficients are protected from those edits. At a right clip of length $r$ the protected prefix shrinks by exactly $r$ coefficients. In all, seven right clips consume 11 of these, leaving the protected low two bits `11` at the first shared wall. Even a left clip in the last wait cannot remove them. Both stay in the same fixed physical coordinates used in the prefix argument. If the earlier predecessor subsequently drops at the leading end, further left edits cease and the protected coefficients remain. A first right retreat of at least two contradicts the candidate's retreat of one at age 0.

**Case 2. The earlier predecessor is gone before that mandatory clip.** Under the oriented ordinary prefix, erasing a bulk singleton with an older surviving block would itself be the earlier orientation failure. The benign alternative leaves $P$ with no predecessor. Confined trips cannot recreate a predecessor, and the right source places its new releases farther right. The fresh marker is far to the left at the real anchor and only moves left. The distance from $P$'s initial leftmost hole to the fresh marker exceeds $3(31+9)$, so the full-passage correction there cannot affect the coefficient calculation through the candidate age 9. With no left cut, its exact word at the next row 1031 is `0x1e8de090d`. If the candidate age-0 and age-5 retreats are both one, the respective intervals of five and four full passes force a retreat of **two** at age 9. The candidate requires one. If $P$ disappears before the proposed event with $G$, the preceding wall is absent in the allowed leading-removal branch.

Both predecessor calculations are checked in Lean. The geometric reduction from raw normalized ordinary turns uses the earlier orientation and ordered-copy lemmas with the stated guard. The result excludes the packed preparation with gap four at the first shared wall of two regular cohorts. In the ordinary oriented branch this preparation is the last step required to create a vulnerable bulk singleton there. If an ordinary thin singleton is created when its preceding gap is at least seven, the next full passage splits it. Losing a leading predecessor does not create the type-2 seam. These arguments exclude this creation route through the young cohort's first handoff. They do not assert safety of all older contacts or any continuation after an earlier guard failure.

## The next right wall after a two-position handoff

If the earlier predecessor retreats by at least two during the mandatory early clip of $P$, its endpoint is at most $-8$. The protection extends to 14 initial coefficients instead of 13. The three surviving low bits of $P$ at its first shared wall are then `011`. Its retreat is **exactly two**. Starting from a regular surviving pair with a retreat of at least two, this value propagates to successive first shared walls as long as the same mandatory early cuts occur and the ordinary source hypotheses hold.

At that shared reset, the new companion's left spacing is four. The outgoing block's new right clock is therefore six. Keep the right marker, the immediate predecessor and the block identities fixed until the next right contact, and permit arbitrary ordinary left cuts at that same left wall. Exclude the leading-marker correction. Left cuts leave the right clock unchanged, so the next right contact still requires exactly six complete common passages. The right-clipped word has odd weight, since substituting $X=1$ into $X^r W_{\rm new}=UW_{\rm old}+1$ gives one. If there is no left cut, its $U$-valuation at the next right contact is exactly six. The valuation of a packed span $n$ is $2^{\nu_2(n)}-1$, which cannot equal six.

If there are left cuts, let $j$ be the number of full passages since the shared reset by the last such cut. Its predecessor retreats by $r$ lane positions and its own leading hole is replaced at distance $s$ lane positions. At the right contact the left clock is $r+s-(6-j)$. Requiring it to be one gives $r+s=7-j$. Two distinct left cuts at a stable left wall are separated by at least one full passage, since the first cut opens a gap of at least seven. If $j>0$, the old word at the last cut is even, owing to a full passage since the preceding edit. The cut toggles one coefficient and makes the word odd. Thus the packed valuation is exactly $6-j$. If $j=0$, the last cut toggles the odd right-reset word to even, leaving valuation at least seven at the next right contact.

| Last left cut at age $j$ | Necessary parameters at the last cut | Necessary packed span $n$ |
| ---: | --- | --- |
| 0 | $r+s=7$ | $8$ divides $n$ |
| 3 | $r+s=4$ | $\nu_2(n)=2$, so $4$ divides $n$ and $8$ does not |
| 5 | $r=s=1$ | $\nu_2(n)=1$, so $2$ divides $n$ and $4$ does not |

In each row, if $n_L$ is the span immediately before the last left cut, the target span is $n=n_L-s+(6-j)=n_L+r-1$. These are necessary conditions and permit older edits before the last left cut. The reduction uses parity and clocks without knowing any of those earlier edit coordinates. It leaves the exact packed-coefficient test for these three cases, and it does not cover right-marker replacement, neighbor loss or an excursion through a token. [Kernel arithmetic](AfterShared.lean) · [Protected projections](CohortCertificate.lean) · [Packed valuation](../696-campaign-2026-11-28T0015/ORIENTATION.md)
