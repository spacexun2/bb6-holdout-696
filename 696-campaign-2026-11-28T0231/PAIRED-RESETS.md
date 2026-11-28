# #696 — A symbolic state for two blocks born at one reset

Take hole coordinates to be physical positions of zero cells. Each block is a maximal consecutive sequence of holes of one residue modulo three. A hole at distance $3j$ left of a block's rightmost hole contributes $X^j$ to its word over $\mathbb F_2[X]$. Write $U=1+X$, $S_n=1+X+\cdots+X^{n-1}$, and $\sigma$ for reduction modulo $X^9+1$. This analysis uses the ordinary #696 sweep on a prefix whose inter-block gaps have length $1\bmod 3$. The stencil and two clipped ends are established upstream. The coupled clock and root calculations below build on the first campaign. [Explorer machine revision](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/commit/51eea2e1bb7b763e17e8f470546b6b12f76cd447) · [First campaign](../696-campaign-2026-11-28T0015/ORIENTATION.md)

## Simultaneous birth and the stable interval

Consider a turn at the common boundary of two bulk blocks $L,R$, clearing the last hole of $L$ and the first of $R$. Assume both blocks survive, the two external wall holes lie within the oriented ordinary prefix, and $L$ has no leading marker clip. Let $r\ge1$ be the length of the old trailing hole run of $L$, and let $s\ge1$ be the lane distance to the next hole of $R$. Let $g_L,g_R$ be the two external gaps before the turn, and $d_L,d_R$ the old degrees in their respective right-anchored frames. If $L_0,R_0$ are the old words, the **one** reset gives

$$
L_1=X^{-r}(U L_0+1),\qquad R_1=R_0+X^{d_R},\qquad
(g'_L,g'_C,g'_R)=(g_L-3,\ 1+3(r+s),\ g_R).
$$

The leftmost contribution of $L$ moves left by three. The rightmost surviving contribution of $L$ retreats by $3r$ and the first surviving $R$ hole advances right by $3s$. The rightmost hole of $R$ and its exterior right wall are untouched. These facts give the gaps and the new spans $d_L+2-r$ and $d_R+1-s$. The two signatures are obtained by the same shared reset on their old masks

$$
(\sigma(L_1),\sigma(R_1))=
(X^{-r}(U\sigma(L_0)+1),\ \sigma(R_0)+X^{d_R}).
$$

All exponents in the signature ring can be reduced modulo nine. The left word is odd in hole count because $(UL_0+1)(1)=1$. The right word has the opposite parity from $R_0$. A bulk guard is needed on $L$ for this parity statement because a leading clip adds another monomial.

Measure each new wall as the integer clock $c=(g-1)/3$. Write $(a,c,b)$ for the left, shared, and right clocks with $c=r+s$. While markers stay in place as lineages, a complete pass through both blocks decrements every clock and multiplies both words by $U$. A shallower event strictly left of the exterior left wall and its immediate predecessor stutters. The first of these three walls to win is the leftmost at the minimum clock. In particular a `111` wall followed by a packed block could be sampled at the **shared** cut only if $a=c+1$ and $c\le b$. At the **outer right** cut the analogous tests are $c=b+1$ and $b<a$. These exact inequalities account for ties and combine both neighboring blocks in a single parameter state. The paired projection of a possible packed word is

$$
U^t\sigma(W) = \sigma(S_{n_0+t}),
$$

where $n_0$ is its initial span and $t$ the corresponding countdown. Both projected equalities, together with their clock inequalities and the winner, are invariant until the first of these walls or a marker intervention. The Lean theorem quantifies over **unbounded** integer clocks and pass counts. It proves closure across the stable interval of the abstract state. The tape interpretation is a written proof checked against raw trips. [Lean abstraction](PairedClocks.lean) · [Raw replay](paired_replay.py)

This model gives a useful transfer across two outer events for the **untouched sibling's individual** forecast. If the outer left cut only clips the left end of $L$ and $L$ survives, the rightmost hole of $L$ is fixed and the word and both walls of $R$ stay fixed. If the outer right cut happens at the right end of $R$, the leftmost endpoint of that block moves left by three, and $L$ and both its walls undergo exactly a complete pass. The individual signature comparison, including the difference of its two clocks, therefore transfers in both cases. The first-of-three filter may change when a competing wall is replaced. The new roots of the two blocks actually touched by that event still need a reset invariant.

The finite census activates 1,685 joint roots on the replay through 34,871,334 raw steps. It checks 1,717 complete passes and 5,992 shallower stutters. The first wall is outer left in 1,043 completed records, shared in 121 and outer right in 515. Six records remain active at the budget end. Both projected first-wall packing tests reject every sampled joint birth. These counts measure the replayed part of the orbit.

## A repeated right cut after a marker is replaced

Suppose the first winner is the outer right wall, at age $b<\min(a,c)$. This fold right-clips $R$. Let $u$ count its old trailing holes and $w$ be the spacing to the next same-lane hole of the exterior block whose first hole is erased. When that next hole exists, the refreshed clocks are $(a-b-1,c-b-1,u+w)$. For a second right cut with a three-one wall immediately to its left, put $P=c-b-1$. The necessary clock conditions are

$$
u+w=P-1,\qquad a\ge c.
$$

If the second cut makes a singleton, the packed input is obtained after $P-1$ full passes from an odd right-clipped word. Its valuation must therefore be $P-1$, forcing $P$ to be a power of two. Positivity of $u,w$ forces $P\ge4$. To select the middle cut immediately in the subsequent local race also requires $a>c$. At equality the left exterior wall wins that tie. The two clock claims are kernel-checked as implications in the projected model. [Lean clocks](PairedClocks.lean)

Let $G$ be the word of $R$ before the first right cut. The exact packed candidate condition at the second cut implies

$$
G=\frac{1+X^u S_{n/P}(X^P)}{U},\qquad
\nu_U(G)=2^{\nu_2(u)}-1 .
$$

Here $n$ is the prospective packed span and $1\le u\le P-2$. The formula is the earlier right-cut ancestor, with its age and right-side replacement fixed by this same pair. Because $G$ has already received $b$ full passes from the joint root, $b\le 2^{\nu_2(u)}-1$. If the original pre-left-cut word of $R$ was even, its new root was odd, so equality holds. In that branch $c=P+(b+1)$ is the sum of two distinct powers of two and $b+1\le P/2$. These are necessary conditions for the uninterrupted repeated-right mechanism. Marker replacement at either outer wall starts a new case. [Right-cut ancestor proof](../696-campaign-2026-11-28T0015/B/TWO-WALLS.md)

Every one of the 515 observed right-first roots exposed a replacement in the same lane. Of those, 230 had enough left clock, and three matched the required replacement geometry. Their $(a,c,b,u,w,P)$ were $(5,5,0,2,1,4)$, $(9,7,3,1,1,3)$ and $(6,4,0,1,1,3)$. The sole dyadic case occurred at trip 6259, step 21,550,236. Its old valuation was 0, and the exact ancestor requires 1. [Finite forward census](paired_replay.py)

## Root type with zero age since an earlier right cut

Suppose the right block at the joint reset just had a right cut, with no subsequent full pass or marker change touching it. Let $K$ be its old word before the earlier cut, $m=1+\deg K$, and let $D=S_m+K$ be its missing-hole polynomial. The first right cut in the original right frame writes

$$
U K+1=U D+X^m.
$$

The new left cut removes $X^m$. If $D=0$, the entire intermediate block was the singleton represented by $X^m$. Otherwise let $u$ and $v$ be the minimum and maximum exponents of $D$. The two clipped ends give

$$
R_1=X^{-u} U D,\qquad s=m-1-v,\qquad
\nu_U(R_1)=1+\nu_U(D).
$$

Here $u$ is exactly the retreat at the earlier right cut, and $s$ is exactly the spacing at the current joint reset. In particular $s$ is the length of the old *leading* packed run of $K$. In this branch the intermediate word before the new left cut is odd, and the new even root $R_1$ keeps the exact deficit polynomial of an earlier source. If the neighbor on the earlier right side survived with next spacing $w$ and its wall never changed, the outer-right clock at the joint reset is $b=u+w$. A packed candidate on the ensuing right cut requires $u+w=r+s-1$. Its target span is $n=m+r-u$, and writing $P=2^{\nu_2(n)}$ it must satisfy

$$
\nu_U(D)=P-(r+s)-1,
\qquad K=S_m+X^u U^{P-(r+s)-1} S_{n/P}(X^P).
$$

These formulas apply once the target right cut is admissible under the race. An earlier different left clip of a surviving right block cannot immediately feed this zero-age branch: that earlier reset left a gap at least seven. Shallow events leaving the block fixed cannot bring its predecessor to the right. Reclosing the same two ordinary blocks therefore needs at least two full passages of their shared gap, or an intervening event that changes their left wall. A full pass through the bulk word gives even hole count. This identifies the zero-age right-cut type as a distinct source of odd pre-left-cut words, under the stated survival and marker assumptions. The census independently checks 415 direct zero-age right-then-left cuts. [Exact two-end identities](composed_clips.py)

## Positive-age older roots, even pre-left-cut word

For a packed candidate of the even case, the pre-left-cut word is $G=X^{n-r}+S_m(X^P)$, with $P=r+s$ and $n=Pm$. Put $R=2^{\nu_2(r)}$. Its exact $U$-valuation is $R$. Then:

- **Older right clip.** If the older retreat was $u$ and no other edits intervened, the intervening full-pass age must be $R$, because its word immediately after right clipping was odd. The older word $K$ satisfies $U^{R+1}K=U^R+X^uG$. If $R\nmid u$, its required valuation is $2^{\nu_2(u)}-1$. If $R\mid u$, the required valuation plus one is divisible by $R$. For $u=r=R$ the exact value is $P-R-1+R((m-1)/2\bmod2)$.
- **Older left clip.** Let $D$ now denote the degree removed at that older left clip and $h$ the subsequent full-pass age. If $h<R$, the older word is odd. If $h=R$, then $K=X^D+G/U^R$. For $R\nmid D$ its valuation is $2^{\nu_2(D)}$. When $R\mid D$ the valuation is a multiple of $R$. The older word has a surviving higher endpoint before the clip, so this sum describes a nonzero polynomial.

When both older markers followed the ordinary clocks, the older right clip had left gap $3R+4$ and replacement parameters $u+w=R+P-1$. Its left gap shrank once at that cut and then through $R$ full passes to reach one. Its right gap after the same passes had to reach the clock $P-1$ used at the projected later cut. For an older left clip with both predecessor blocks surviving and the left wall unchanged, $h$ is the older reset clock $r_0+s_0\ge2$. This rules out $R=1$ in that stable older-left family.

For the first case put $Y=U$. Modulo $Y^P$ the nonconstant part of $G$ equals the one in $Y^R S_{r/R}(X^R)X^{-r}$. Dividing by $Y^R$, the factor $S_{r/R}(X^R)$ has constant term one and only powers of $Y^R$. Thus an exponent $u$ indivisible by $R$ contributes the first term below $Y^R$, exactly at degree $2^{\nu_2(u)}$. When $u$ is divisible by $R$, all powers in the original numerator are multiples of $R$. In the special case $u=r=R$, the numerator reduces modulo $Y^{2P}$ to $(1+e)Y^P+eY^{P+R}$, with $e=(m-1)/2\bmod2$. For the older left clip, $h<R$ leaves no constant term in $G/U^h$ in the $Y$ coordinate. At $h=R$ it has constant one and only powers of $Y^R$, giving the stated alternatives for $X^D$. The arithmetic checks use 4,164 exact polynomial quotients. [Verification](composed_clips.py)

## Remaining induction

The parameterized family is exact between resets and gives several explicit root types. A new reset may join a surviving block from an earlier event to its other neighbor. The source values of the two new masks and the two endpoint spacings must then be constrained jointly by the histories of those overlapping pairs. Stage one exhibits a private aligned seed creating a matching new clock from previously rejecting individual forecasts. The new constructions give the same paired root with either winner after replacement and hide the replacement information behind arbitrarily many exterior endpoint holes. The raw census establishes the named origin counts and rules out observed matches. A proof for all later pair births still needs a reachability invariant connecting neighboring reset histories and the right boundary source. [Earlier obstruction](../696-campaign-2026-11-28T0015/wide/SyntheticGate.lean) · [First replacement obstruction](B/PAIR-RACE.md) · [Deep marker lookahead](MARKER-LOOKAHEAD.md)

### Old lineages and blocks emitted by the right edge

On a stage with oriented input and output and an ordinary sweep across the relevant prefix, a complete interior block preserves its physical residue through its passes and clips. Its nearest other-residue neighbor cannot cross it. A full pass moves the next left endpoint by three through a gap of at least four. A right clip moves the clipped right endpoint left, and a left clip moves its first surviving endpoint right. A bulk right-clipped block survives through its shifted left endpoint. If its right neighbor were deleted as a singleton, the two surviving residues would give type two, contradicting the output guard. At the moving marker the leading block may disappear after both of its end clips, and the neighboring singleton can disappear with it. Consequently, before the first interior orientation failure, the survivors in an ordinary prefix keep their original order. No interior block starts a new lineage there. Blocks can enter the tracked region from the right, where the bounded suffix provides separate information.

Following the exact words from trip 3966 to step 34,871,334 identifies 11 old lineages and seven later entrances. All seven later lineages first enter within 24 cells of the chosen cut. Among the three measured matching replacement geometries, both of the deeper events use three lineages present at trip 3966. The nearest event, at trip 7704, uses three lines first seen at trips 3994, 4238 and 4610. The distinction is exact for this finite replay. The geometric law allows a proof to analyze a fixed initial stock and a separately constrained incoming source. It leaves the interaction of those stocks at future resets to be proved. [Lineage replay](lineage_replay.py) · [Finite boundary source](RIGHT-STATIONARITY.md)
