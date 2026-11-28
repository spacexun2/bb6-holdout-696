# #696 — Oriented wall gaps and the remaining left-hand induction

A normalized deep start is A on a fresh blank followed by an ordinary first run. The forced three-step left blip, if any, has already been taken. List the physical zeros after the fresh marker, and group consecutive listed zeros of the same residue modulo 3 into nonempty blocks. An inter-block gap has type 1 or 2, its length modulo 3. Call a region oriented when all its inter-block gaps have type 1. Consecutive holes in the same block have type 0.

The old left scan and Pascal rule are prior work. The new reduction tracks *which block is erased* at a turn and incorporates the expanded right certificate. [Pinned Explorer wall analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L246-L328) · [Exact trip grammar](TRIP-LANGUAGE.md)

## Exact origin of a new type-2 gap

In an oriented prefix of a deep row, no first token can have its two bounding zeros there. The first F of a token episode reads the cell immediately after a gap of two, following B1 then D0. The raw parser arrives at B at the start of a length-one run with a zero immediately to its left, except for the first run, which has length at least two. Thus the phase-orientation check is sufficient to forbid F contacts whose preceding gap is in the checked prefix. A shallow blip changes only its two leading cells to ones.

Consider an entirely oriented tape and its next ordinary trip. It turns at the first pair of consecutive zeros (apart from an initial shallow trip). Write (L) for the residue block ending in the first zero of the pair, and (R) for the block starting at the second. The rule for this ordinary turn has the following effects.

- Every fully passed, noninitial residue block is multiplied by (1+X). Its leftmost hole moves three cells left, and its rightmost hole stays fixed. Neither endpoint contribution can cancel. Fully passed adjacent blocks were at distance at least four, so different residues do not cross, and their gap shrinks by three with the same type. The initial block may lose its leftmost shifted contribution to the moving marker. Unless it is also (L), its rightmost fixed hole survives.
- (L) is clipped at its right. If it is not the first block, the leftmost new contribution survives. If it is the first block and hits both clips, it can vanish. Vanishing at that end simply drops the first block. [Left recurrence and both clips](LEFT-RESET.md)
- In (R), the turn deletes its first hole and does not modify its remaining holes. If another hole survives then the outgoing gap still joins the same residues. If (R) is a singleton and (L) survives, the new gap joins (L) to the next block after (R), advancing **two** residues and giving a type-2 gap. If both (L) and (R) vanish, both are at the left end and no new inter-block gap is formed.

Consequently an ordinary normalized step from an oriented tape creates a type-2 gap **iff it deletes a singleton right-hand block and its predecessor survives**. Infinite implicit blanks supply the following block if a turn reaches the right boundary. The statement holds locally when the written cells and the groups in the asserted merge are in an oriented prefix and no token edits enter that region. It need not preserve orientation near the right boundary. The exact ancestry also gives a transport bound for surviving gaps. Their right-hand hole can move at most three cells left. If a cut leaves only later holes of the same phase, it moves right.

This reformulates the moving-left problem. A first-block alignment change is allowed. A proof that excludes every alignment change is stronger than the needed orientation invariant.

## Join with the later right graph

At the start of trip 3966 (8,803,587 successful transitions, head −3967, right record 139), the observed 119-cell suffix is vertex 429 of the expanded table. With arbitrary A/B/D arrivals, its reachable subgraph has 82 windows and no fatal edge. Every window has a hole within its first 26 cells, and all inter-hole gaps wholly inside its first 114 cells have type 0 or 1. The larger 125-window subgraph when F is also admitted has no type-2 gap wholly inside the first 17 cells. These are statements about the table; the raw timing and the identity of the late seed were independently replayed. [Late graph check](wide/LateWindow.lean) · [Late seed generator](late_suffix.py)

Write $P=M-118$ for the 119-cell cut, where $M$ is the rightmost visited coordinate. The induction has two components. The window is in the 82-state graph and all consecutive holes through the **first hole of that window** have type 0 or 1, including the pair crossing $P$. The intrinsic 114-cell property extends this to all pairs whose right endpoint is left of $P+114$. It excludes F on arrival at the outer cut and any first token contact before $P+115$. Any actual arrival at $P$ therefore uses A, B or D and keeps the suffix in the late graph.

After a complete trip, the new cut is at most $P+2$. The first hole of its window is at most $P+27$ in the old coordinates. A violation of the new left/exterior orientation must have its right endpoint at most $P+27$. If it is an inherited inter-block gap, its old right endpoint was at most $P+30$, by the three-cell transport bound. Such a gap already satisfied the older guard. Later token chains cannot affect cells in this range. In the exact atom law later atom types only affect the end bit of the preceding atom, and all token fills start more than 80 cells to the right of the range. The same follows from Explorer's stencil and the two explicit token edits. For a turn within the range there is no earlier F and the ordinary clipping rule applies. The only remaining way to violate the new left/exterior orientation there is a singleton-deleting merge. If a normalized trip never touches the 119-cell cut, the suffix stutters and the same argument applies with zero growth.

Thus, from this late seed, **excluding actual singleton-consuming turns with a surviving predecessor whose outgoing gap can reach the left/exterior prefix suffices for the remaining left proof**. Wall lengths alone cannot exclude them. A guard only to $P+13$ admits migration from a previously existing type-2 gap. The reproduction has a synthetic example at vertex 221 after hypothetical entry schedule A D A A. Its left stub is 11011. The old bad pair is outside the guarded region at relative positions 3 and 23. After growth by two the bad pair lies within the new guard at positions 4 and 21 in the new left frame. Even the stronger guard alone permits singleton preparation in the larger 82-state abstraction. The two-cell extension with orientation-approved entries closes that specific export route. Its 19-state graph forces A at the only surviving 119-cell export vertex. [Interface experiments](late_suffix.py) · [Two-cell guard proof](RIGHT-WINDOW.md)

From the later recurrent seed of the 121-cell version, the original near-window exception can also be removed. Tracking nine exterior cells jointly with the right vertex forbids the packed run behind a `111` wall at vertex 12, even when shallow turns that touch this band can occur at any admitted time. The remaining cut analysis concerns clocks arising farther left or at the moving left marker. [Recurrent exterior proof](BOUNDARY-FEED.md)

## Candidate source after a left cut

Consider a bulk block with old word $G$ anchored at its rightmost hole and degree $d$. A left cut deletes its leftmost hole. Assume its left predecessor survives and the same two walls follow the two-wall clock until the candidate. Let $r$ be the old predecessor's consecutive right-end hole count, and let $s\ge1$ be the distance in lane units to the block's next left hole. The new anchor word is $H=G+X^d$, of degree $d-s$. The left gap is $1+3(r+s)$ and the right gap is unchanged. A later right turn behind a left wall of three ones must have

$$
t=r+s-1,\qquad D_R=3(r+s)-2,\qquad n=d+r.
$$

Here $t$ is the number of full passes and $n$ is the candidate span. The span is independent of the spacing $s$. The identities come from subtracting three from both gaps on every pass and adding one to the degree.

Put $P_2=2^{\nu_2(n)}$ and $n=P_2m$ with $m$ odd. With $U=1+X$, the exact all-y condition for that epoch is $U^t H=S_n$. Using $S_n=U^{P_2-1}S_m(X^{P_2})$, equivalently

$$
r+s\le P_2,\qquad G=X^d+U^{P_2-(r+s)}S_m(X^{P_2}).
$$

If the old $G$ has an even number of holes then $H(1)=1$, so $P_2=r+s$ is mandatory and the remaining part of $G$ has holes only at multiples of $P_2$. If $G$ has odd weight then $P_2>r+s$ is necessary. This is the left-cut counterpart of the right-cut ancestor in the two-wall note. [Right-cut ancestor](B/TWO-WALLS.md)


## A finite endpoint test and its limit

There is one more exact valuation test on the word *before* the cut. If the old left-cut word is even and the candidate can be all-y, write $Y=1+X$ and use $P_2=r+s$. Modulo $Y^{P_2}$, $S_m(X^{P_2})$ equals 1 because $m$ is odd. Since $d=P_2m-r$, the first nonconstant term of $X^d=(1+Y)^d$ has degree $2^{\nu_2(r)}<P_2$. Hence the old word has exact $U$-valuation $2^{\nu_2(r)}$. For a right-cut ancestor the formula is $G=(1+X^r S_m(X^{P_2}))/U$ with $1\le r\le P_2-2$. The same expansion gives exact old valuation $2^{\nu_2(r)}-1$. Any earlier uninterrupted full-pass age of the old word is bounded by its valuation. This extra check leaves six left-cut cases and no right-cut case in the finite census. None of the six matches the all-y signature.

Under a full pass the first (m) coefficients at either endpoint evolve by multiplying by (1+X) modulo (X^m). For the left endpoint, reverse the coefficient order first. Reversal exchanges the two endpoint anchors and does not change the factor (1+X). Over the two-element field (U^{2^a}=1+X^{2^a}), so the modular period divides the first power of two at least (m). Six coefficients at each end therefore require only a pass count modulo 8. The period-8 instance is checked for all 64 six-bit words in Lean. [Rule 102 endpoint check](EndpointRule102.lean)

A single missing hole in either of those endpoint samples (within the actual span) suffices to reject all-y. The samples need rebasing at a cut. A right cut followed by an endpoint retreat of (r) lane positions requires (G) through coefficient (m+r-1) to get the new first (m). Wall-clock data alone do not supply the extra coefficients. For an explicit synthetic pair sharing both six-cell ends and the entire observed turn schedule, take (P_2=8,r=2,m=3) in the right-clip formula and (G=1+X+X^{10}S_8(X)). Flipping coefficient 8 preserves both input endpoint words and span. At the next right cut the unmutated lane has 24 holes. The mutation removes the two interior holes at −48 and −24 because (U^8 X^8=X^8+X^{16}). Both ends still agree at that cut. The raw run uses a fixed common far-right tail and reaches the same 14 turn coordinates, with any token activity far to the right of this lane. [Endpoint pair and orientation replay](check_orientation.py)

## Finite evidence and next proof step

The raw replay reaches step 34,871,334. The last normalized snapshot with a type-2 gap entirely to the left of the last 106 cells is at 8,520,099 (trip 3902), at absolute cells 9 and 11. All 2,250 tested normalized rows from the late seed satisfy the joined orientation guard through the first 114 cells of the right window.

There are 1,708 ordinary bulk right turns to the left of the rightmost 106 cells after the late seed, 424 of which have a left `111` wall. All 424 are rejected by a missing hole within the first six at one end, with the smallest span 5. Exact forward ancestry assigns 323 to a stable epoch following a left cut, 100 to a right cut, and one to the seed. Their maximum full-pass ages are 10 and 6 for the two cut types. The length, age and parity conditions leave only 48 left-cut candidates and one right-cut candidate, plus the seed. The two exact valuation checks leave six left-cut cases in total. This is a census of finite data. It does not bound future ages or assert that all future roots have known endpoint words. [Ancestry census](trace_wall_roots.py) · [Nine-bit signature](CYCLIC-SIGNATURE.md)

### Composing two resets rejects the six observed candidates by valuation alone

For an even pre-left-cut word, the candidate template above requires $G=X^d+S_m(X^P)$, where $P=2^{\nu_2(n)}=r+s$, $n=Pm$, and $d=n-r$. Track the previous clipped epoch of this same block. Two explicitly guarded cases suffice for all six observations.

**Earlier right clip, $r=1$.** Suppose the earlier right clip removed a consecutive right-end run of length one and exactly one full pass followed it before the cut on the left. Write $K$ for the block immediately before that earlier right clip. Its clipped form is $(UK+1)/X$ in the new frame, so $U^2K=U+XG$. Substituting $Y=U$ and $X=1+Y$ gives

$$
U^2K = Y+X^n+X S_m(X^P)
       = (1+e)Y^P + eY^{P+1} \pmod{Y^{2P}},\qquad e=(m-1)/2\bmod 2.
$$

Here $X^n=(1+Y^P)^m$ has coefficient 1 at $Y^P$, and the degree-$P$ coefficient of $S_m(X^P)$ is the parity of the sum of $0,\ldots,m-1$. Since $P\ge2$, the exact valuation required of $K$ is $P-2+e$.

**Earlier left clip, $r\ge2$ a power of two.** Suppose exactly $r$ full passes followed that earlier left clip and the deleted exponent $D$ was odd in the same right-anchored frame. Then $G=U^r(K+X^D)$. As $d=n-r$, the polynomial $G(1+Y)$ has powers at multiples of $r$ and leading term $Y^r$. Thus $G/U^r$ in the $Y$ coordinate has constant 1 and no linear term. The odd $D$ contributes constant 1 and a nonzero linear term to $X^D$. It follows that $K$ must have valuation exactly one.

| Candidate trip | Span | Previous clip | Required valuation | Measured valuation |
|---:|---:|---|---:|---:|
| 4205 | 134 | right | 1 | 0 |
| 4692 | 178 | right | 0 | 1 |
| 5120 | 174 | right | 1 | 3 |
| 5826 | 236 | left | 1 | 7 |
| 7382 | 46 | right | 1 | 2 |
| 7651 | 92 | right | 3 | 4 |

The formulas are written deductions. The script independently checks 120 exact polynomial quotients and replays the six guarded ancestry comparisons on the raw orbit. This leaves the infinite induction on which paired roots can be created, including cases where the previous full-pass age or clip type differs. [Composed valuation replay](trace_wall_roots.py)

The next proof should track the actual words exposed at **left cuts** and check the precise ancestor template when the two wall clocks align. The finite comparisons motivate an invariant of two blocks sharing a reset, with their common clock, signatures and clipped endpoint valuations. Existing synthetic failures admit every geometrically compatible new root, so further finite ancestry by itself cannot establish that invariant.

