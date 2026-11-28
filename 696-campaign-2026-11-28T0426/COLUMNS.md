# #696 — Conditional column periodicity and the missing update schedule

The right edge's fourteen active visits correspond to 31 visible source moves in the settled width-217 frame. Two of those moves grow the record by two. The source theorem allows arbitrarily many outside-only trips between visible moves. Throughout this note, an outside index of zero denotes the cell immediately left of the width-217 cut. An outside index increases to the left. [Second-segment source theorem](../696-campaign-2026-11-28T0231/STEADY-SOURCE.md)

## Lucas doubling when the drives are periodic

On a physical column inside a fully passed ordinary prefix, the hole bit satisfies

$$
z_{t+1}(p)=z_t(p)+z_t(p+3)
$$

over `GF(2)`. An unwritten column keeps its old value. Near the turn the exact raw rule replaces one or two exposed hole bits by zero, and uses the truncated stencil on the left. A leading-marker correction is a separate boundary term. Represent one pulse, including any prescribed partial writes, by an affine triangular map. In the ordering from right to left each output uses its own bit, bits earlier in the ordering, and known boundary inputs. If these maps and boundary data have a common period of $M$ pulses in a fixed frame, compose one period to get $v\mapsto A v+b$ on $d$ consecutive columns. Adjoin one constant bit first. In the augmented $D=d+1$ dimensions the linear map $B$ is lower triangular with diagonal entries zero or one.

The matrix $B^2+B$ is strictly lower triangular, hence $(B^2+B)^D=0$. For $P$ the least power of two at least $D$, the characteristic-two binomial identity gives

$$
B^{2P}+B^P=(B^2+B)^P=0.
$$

Multiplying by $B^{n-P}$ for $n\ge P$ gives equality of the orbit at period indices $n$ and $n+P$. Thus after at most $P$ whole periods the trajectory is periodic with period dividing $MP$ pulses. In the synchronous pure Rule 102 case, $A=I+S^3$ for the one-place inward-to-outward shift $S$, and $(I+S^3)^{2^k}=I+S^{3\cdot2^k}$. This is the Lucas-style dyadic part. Lean proves scalar doubling for a prescribed periodic XOR drive and for any prescribed periodic sequence of Boolean maps, including holds and constant resets. [Scalar kernel theorems](Columns.lean)

The moving frame makes a stronger conditional prediction. If the masks for every effective exterior operation repeat over a whole source period, there is a net four-cell growth in that period. An input bit at index $i$ can only affect outputs at index at least $i+4$, because every intervening move uses only right-to-left stencil or constant assignments. The linear part of the period map is then nilpotent under width-$d$ truncation after at most $\lceil d/4\rceil$ periods. There is a unique fixed profile at the strobe after that many periods, conditional on repeating masks and boundary data. Other forced mask periods can be grouped into a common period first. An exact proof of eventual periodic update masks would therefore be enough for column recursion. The right-source certificate supplies the masks of its own 31 visible moves and leaves the outside-only operations in between.

## Update masks are endogenous

A fixed ordinary trip stops at the first physical `00` encountered by the right sweep. Thus knowing the right columns and their phase still leaves the question of which column is the delimiter. The missing information concerns the paper **left** of the column one would like to update. The condition is stronger than specifying its inward drive bit. A safe token mode can add another input to the same decision.

There are two precise checks.

- A private pair of raw inputs has the same entire 217-cell source word at row 1034 and identical nearest two exterior cells, as required after the phase-18 growth. One input has outside zeros at physical coordinates $-5,-4$, the other at $-6,-5,-4$, with the cut at zero. The first outside delimiters are respectively at $-4$ and $-5$. After one ordinary trip and the forced leading blip, both start at head $-84$ with the same source word. Their bits at physical $-4$ differ. Their next trips reach the same source successor, row 1035. The output assertions are checked in Lean from the raw table. These tapes are private inputs. [Kernel witness](Columns.lean)
- The first two periods in the actual blank-tape continuation have identical 31 source moves. Their outside turn schedules already differ within eight cells of the moving cut. In row 1004 of the second cycle only, trip 2,278,105 finishes a turn at outside index 5, cumulative step 2,724,866,658,687. Through width 4 the two projected schedules agree. Through width 8 there are one and two outside-effective turns respectively, and through width 4,096 there are 677 and 671. The evidence refutes inferring the schedule from the current source phase, even along the real prefix. It leaves open an eventual period determined by a larger history. [Exact readout](schedule.tsv) · [Comparison script](compare_schedule.py)
- A bounded follow-up completes six source periods through step 22,199,985,920,834. All six schedules agree at width 4. Widths 8 and 16 have two and five different schedules respectively. At width 48 every period has a different schedule. This run had a 7,200,000-trip ceiling, stopped after 6,503,996 trips and took 233 seconds. It extends finite schedule evidence. [Schedule](schedule-six.tsv) · [Bounded replay](replay-six.txt)

## What still needs proof

The earlier width-1,536 repeat is of **sets of admitted active-entry masks** after abstracting all permitted shallower schedules. A periodic sequence of sets may contain different choices on successive visits. It does not impose a periodic time sequence of masks on individual raw trips. In particular that repeat is compatible with the measured schedule discrepancy.

For a fixed physical interval, after excluding visits to its right, the rightmost modified cell of any trip that reaches the interval switches from zero to one. The finite interval's binary word, read from right to left, increases. This bounds the number of effective outside updates in a fixed band between two source moves by the number of its possible words. It gives a terminating wait relation at finite width and no formula for the choices as width increases. A future column proof needs a uniform restriction on reachable sequences of these outside delimiters, or a compatible description of the projected wait closures for all widths. It must cover the moving fresh left marker or show its influence cannot catch up to the growing right cut. The previous identical-endpoints counterexample precludes adding any fixed number of extra endpoint samples as a universal repair. [Progress and confinement](PROGRESS.md) · [Earlier replacement obstruction](../696-campaign-2026-11-28T0231/MARKER-LOOKAHEAD.md)

## A sharper candidate from active-entry profiles

At widths 192, 384, 768, 1,536 and 3,072, the exact finite model includes every admitted shallow schedule. In this paragraph the counting origin is the 121-cell inner cut, as in the earlier width-96 graph. At each active index, the entry masks all have a single common prefix through the nearest $w-3$ exterior cells. The phase-indexed sets eventually repeat after 14 active moves at every selected width. The eventual common profiles agree when restricted from a larger sampled width to a smaller one. The largest enumeration explored 948,025 local states before proving the finite repeat. These are statements of the finite ordinary projection.

Compare two active entries of the same phase from any two reachable active indices in that finite model. Restrict to pairs that agree on the nearest nine columns. In 9,565,420 comparisons across those selected widths, if the entries agree through the first $d$ exterior columns, their same-phase successors one period later agree through at least $d+3$, truncated at width $w-3$. This quantifies over the histories represented by the finite allowed schedules and includes the periodic tail. Since the cut moves four physical cells right, a three-cell gain means that the influence of the first difference advances toward the right by at most one physical cell per period. Lean checks the implication that an unbounded version of this gain, applied to consecutive real profiles sharing an initial prefix, would make every fixed-depth active-entry profile eventually stationary. This would give a coherent spatial word for each phase without a periodicity assumption on the update masks themselves. The controlled depths would grow by three per period while the cut moves by four. Intermediate waits and the inherited far-left stock still need separate control.

Orientation, ordinary readiness and agreement on the same nearest nine columns do not prove the gain. In the 26-cell projection there are oriented phase-5 active-ready private words `0x88802` and `0x888802`, with no visible pair until the active visit. After a full period of canonical moves, including the following waits up to the next phase-5 active-ready row, their words are `0x820090` and `0x20090`. The first disagreement stays at index 23. Lean checks all intermediate orientation flags in this example. A proof of the gain therefore needs a restriction specific to reachable histories. At width 3,072 the phase-5 stationary prefix also has 117 distinct sampled subsequences at offsets modulo 128. Any two-automatic spatial profile extending these particular prefixes would need at least that many distinct members of its two-kernel. This counts differences in the model's samples, without asserting automaticity or ruling it out. [Exact profile test](profiles.py) · [Output](profiles.txt) · [Conditional stability and an active-ready obstruction](Columns.lean)

## Keeping the real order as local corrections

In a fixed frame whose indices increase leftward, an ordinary fold with delimiter at $q$ acts away from the fresh left marker as

$$
T_q(z)_i = z_i + [i\ge q+4]z_{i-3} + [i=q] + [i=q+1].
$$

The last terms erase the old pair. The shift starts four cells to the left of its right member, since the stencil stops reading past the left member. This exact expression applies on supported columns when the local move is ordinary. It leaves out the separately identified leading-marker correction.

For two selected cut coordinates $a<b$, swapping their affine maps changes only indices $b+3$ through $b+6$. Indeed below $b+3$, the larger-index map can contribute only its erasure constants, which the other map cannot read at its inward position. At and above $b+7$ both compositions use the same pure stencil twice. The exact difference in the remaining band is the sum of $z_{i-6}$ on $\max(b+4,a+7)\le i<b+7$ and a constant flip on $i=b+3,b+4$. Lean verifies the four-column support claim for arbitrary tapes and coordinates. A concrete affine input also shows that retaining the count of cuts at each coordinate alone does not determine the output. The identities are about the algebra of known cuts. They give no licence to reorder the operational trajectory.

This suggests describing a complete period by ordered cut corrections rather than assuming the list of cuts repeats. Their subsequent stencil propagation is directed away from the right source. A useful next test is whether reachable correction locations can intersect all the deficit coefficients of a would-be packed block with both fatal wall spacings. The output identities do not establish that restriction. [Cut-swap kernel proof](CutComposition.lean)
