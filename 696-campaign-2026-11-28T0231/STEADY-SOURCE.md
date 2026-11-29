# #696 — The exact settled right source and its outgoing block

Use the width-96 exterior certificate together with the recurrent width-121 inner window. Let $P$ be the 121-cell cut, and let $C=P-96$ be the cut at the farthest-left edge of the combined band. The source analysis starts at the first active phase-18 growth **after** the projected rank is zero. It assumes that the tape still obeys the ordinary-entry guard around both cuts. The fresh left marker is well left of $C$. Outside-only trips can interrupt or defer any source transition. [Starting projection and rank](RIGHT-STATIONARITY.md) · [Ordinary raw stencil](OrdinaryStencil.lean)

## Eight projected possibilities become one physical cycle

Starting at row 1007 of the settled graph, the finite projection permits eight sequences returning to that row. Their extra edges are optional crossings at the far-left fringe of the band, all in phase 6. A physical fringe fold at $C-1,C$ additionally requires a hole at $C-1$, the first outside cell. Track just that additional bit. At steady phase 18 a growth places two ones just outside the new cut. During the following phase 6, the primary source transitions preserve the nearest outside cell as one. A trip turning strictly farther left can clear a hole there, and cannot create one. The extra fringe edges therefore cannot occur. Applying the same check after each subsequent phase-18 growth gives the unique source path whenever the visible moves are reached. Lean checks the one-bit guard for every canonical state, and `canonicalPath` lifts the check to arbitrary sequences of modeled moves, indexing the result by the number of visible ones. [Guard and canonical cycle](SteadyFeed.lean) · [Independent enumeration](steady_feed.py)

The physical period has 31 visible moves. It contains 14 active visits to the 121-cell window and 17 ordinary folds in the 96-cell exterior band. The record grows by four cells. The exact physical packets are $11$ at phase 18 and $01$ at phase 6, in left-to-right order. Source moves may be separated by any number of shallower trips.

## The farther-left update and the necessity of outside folds

Write holes farther left than $C$ as $G(X)=\sum_{j\ge0} z(C-1-j)X^j$. Each visible canonical move sweeps all three source cells at $C,C+1,C+2$. In particular, every internal shallow turn on the 31-move path is at least two cells to the right of $C$. An active visit sweeps the same local prefix. Let $J$ be those three known hole bits in reverse physical order as a polynomial, $g$ be growth, and $K$ be the new two-bit packet for a growth. Each source pulse has the exact action

$$
G'=X^g\big((1+X^3)G+J\big)+K.
$$

A leading-marker correction can be applied separately when the padded whole tape is used. At a fixed positive distance to the left of the cut, this correction acts only at the fresh left edge. If no additional outside edits touch the coefficients under consideration, the composition of a full source period starting just after a phase-6 growth (row 1007) is

$$
G'=X^4(1+X^3)^{31}G+H,\qquad H=\text{0x20100804820000122cb4c02}.
$$

The constant is written as a hexadecimal coefficient mask, with the constant term in its lowest bit. Lean checks the count, the packets and $H$. For arbitrary initial masks that agree through $n$ exterior coefficients, $k$ such uninterrupted periods give agreement through $n+4k$. This is a kernel theorem based on shifts and XOR. In particular, three periods ignoring outside edits force holes at outside indices 8 and 9 irrespective of the initial word. That pair forces an earlier outside fold before the next phase-5 visit. Thus the complete dynamics must retain some outside shallow edits. A stream that simply applies the affine period by itself cannot describe all the left work. [Kernel agreement and forced pair](SteadyFeed.lean) · [Moving marker](BAND-EXTENSION.md#the-moving-left-marker-at-arbitrary-width)

## One outgoing block and the first two contacts of its partner

At the stable phase-15 turn in row 1025, the band has visible holes $1,4,7,10,11,14$ measured **rightward from $C$**. Its turn starts at $Q=C+10$. The first four listed holes form the packed right end of the block being right-clipped, with the second erased zero at $C+11$. The companion block's next hole is at $C+14$. This is the unique row of the canonical cycle at which a right endpoint in the band passes to the outside. At the two growths no old group right endpoint belongs to the ceded pair. These finite tests concern interior groups with the ordinary orientation guard.

To determine how far the outgoing endpoint retreats, track the first three outside cells as a separate finite system. At the preceding phase-18 growth their mask is 0 or 4 since the first two cells become ones. An outside-only turn can either clear their leftmost cell, erase their first available adjacent pair, or leave the three alone. It cannot create a new one of these hole bits, since the direction of the shifted term from a turn entirely outside is farther left. Any such non-stuttering edit clears at least one hole. For each source pulse take the closure of these small edits and require any visible adjacent pair in the three cells to be gone before the next pulse. The 22 pulses from after phase 18 to before row 1025 force the **unique mask 0**. Thus the next old hole that would extend the trailing run to five, at $C-2$, is absent. The two retreat parameters are exactly $r=4$ and $s=1$. The exported endpoint is $C-2$, the shared countdown is five, and the initial right-wall clock of the companion is one because its last hole is at $C+41$ and its next marker at $C+45$. [Outlet data, arithmetic and three-cell closure](SourceOutlet.lean) · [Exit row test](SteadyFeed.lean)

If the exported block itself becomes a singleton, its pre-cut content was the four-hole packed word. Its old predecessor, if present, is at or left of $C-4$ by the zero outside mask. Under orientation the old preceding gap is at least seven. The new left gap is at least four, so this new singleton cannot be swallowed from the left before a full pass splits it into two holes. Outside shallows preserving the oriented prefix cannot move its predecessor closer.

The next visible advance fully passes the retained right companion, after which the canonical source right-clips it at $C+41$. The old trailing count is $u=1$ and the next same-lane replacement is three cells beyond the removed marker, giving $w=1$. Its right clock becomes two. The next two visible folds fully pass it, before another right clip at $C+38$. Because the just-clipped word was odd, its valuation at that second clip is exactly two. The packed-word valuation would have to be one less than a power of two, so it cannot be packed. The table shows its shifted first hole at $C-1$ by the stencil and other surviving holes inside the band. The immediate possible outside cut at $C-2,C-1$ therefore cannot swallow the whole right companion in that first new epoch. Outside turns can delay this sequence and alter the farther-left sibling, and they cannot change the recorded companion while its first hole is still inside the band. [First two recorded right cuts](SourceOutlet.lean)

### The companion's first stable interval after departure

The right-clipped companion at row 1031 has holes at $C-1,C+11,C+14,C+17,C+26,C+32,C+35$. Its next wall marker is at $C+45$. In the frame based at its rightmost hole this is word `0x11cb` with right clock three. Assume no new left or right clip changes it before its first gap-two F episode. There can be at most three complete passes before such a contact, provided the right marker keeps its lineage.

| Number of complete passes | Initial packed run | Distance to first remaining same-lane hole | Remaining right clock |
|---|---|---|---|
| 0 | 1 | 4 | 3 |
| 1 | 2 | 4 | 2 |
| 2 | 1 | 2 | 1 |
| 3 | 5 | 6 | 0 |

In each row the F episode meets an internal missing hole and resolves at D1. Its right clock is less than the distance needed for a second gap-two contact under the same markers. If that clock is zero the right cut can occur on the repair return itself. This certifies the first possible **F episode** as well as the ordinary singleton test, for one more guarded interval of this source family. Later overlapping resets or changes of either marker still require a joint invariant. [Lean table and inequality](SourceOutlet.lean) · [First F and repair laws](DEEP-CHAINS.md)

## Applicability to the blank run

The eventual source theorem is conditional on the measured initial suffix, the ordinary-entry regime and enough visible moves to enter rank zero. The early replay reported here does not reach rank zero. A later replay reached rank zero and the guarded source anchor. [Later replay](../696-campaign-2026-11-28T0426/PROGRESS.md) A separate macro replay capped at 350,000,000 raw-equivalent steps stopped at 349,986,167, with 352 visible moves, 181 active visits and last projected rank 584. Eleven individual trips were cross-checked with the independent instruction-level simulator. This leaves the finite transient into the settled source distinct from the unbounded left induction. [Bounded anchor probe](steady_reachability.py) · [Recorded output](steady-reachability.txt)

The independent source replay also starts three private tapes from the settled right seed with different farther-left words. It compares raw and macro configurations on every return over two periods, including the two outlets four cells apart. These are direct checks of the local theorem with its source guard. Their left tapes are supplied as inputs. [Private source replay](steady_feed.py)
