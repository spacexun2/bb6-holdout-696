# #696 exterior block lineages

A hole is a physical zero. Exclude the moving fresh marker and any forced three-step left blip. A block is a maximal run of consecutive entries of the ordered hole list with a common residue modulo three. Its holes may be far apart. The exterior cut $C$ is the left boundary of the width-96 band. A *visible pulse* means a non-stuttering transition of the canonical 31-move source path. A *wait* comprises the intervening trips that turn farther left.

## The old stock and the source

The first guarded row 1034 on the blank trajectory is after 1,776,592 complete trips and 1,658,474,837,286 successful raw steps, at $C=53$. There are **40** nonempty blocks entirely to its left, followed by **one** crossing block with endpoints 44 and 86 and word `0x5b29`. The 40 gaps linking these 41 blocks are all $1\bmod 3$, and every one of these blocks has multiple holes. The 11 older tracked lineages are an earlier sample of special interest. This census accounts for the additional stock already present by the time the source begins to repeat.

Tag the stock at this anchor and retain a source label for blocks still inside or crossing the cut. During a successful trip wholly to the left of an unchanged sentinel, the raw ordered-copy theorem assigns every surviving block to surviving old labels, in order. It permits a deletion or a merge of surviving labels. It forbids any old label contributing to two separated output blocks. With ordinary type-1 gaps throughout the affected region, a first bulk deletion on the right of a fold with a surviving left block creates a type-2 gap. Until that event, an ordinary fold can drop a leading block or two leading blocks. Once a surviving block has no predecessor, exterior-only trips cannot prepend one.

For a canonical guarded period the growth moves cede no old right endpoints. Row 1025 is the only visible move that puts a band block's right endpoint strictly outside. Its right clip advances the cut at neither end, retreats its endpoint by four lane positions and removes one leading hole from its right companion. Assign every such handoff the source cohort whose history culminates in that release. The initially crossing block must still be accounted for, even if its eventual release uses this row. Thus along a prefix where the source guard applies, a wholly exterior block has an anchor label, a released source label, or a union of surviving labels following a merge. The argument uses the raw ordered-copy theorem for confined trips and the finite exit and growth checks for the visible source. The stronger formulas for an individual word below require an ordinary history with fixed endpoint identities. [Raw ordered-copy theorem](../696-campaign-2026-11-28T0426/RawGroupCount.lean) · [First orientation loss](../696-campaign-2026-11-28T0015/ORIENTATION.md) · [Canonical source and exits](../696-campaign-2026-11-28T0231/STEADY-SOURCE.md)

The shared output parameters $(r,s)=(4,1)$ specify endpoint retreats. They leave the outgoing word undetermined. Two successive actual outgoing words are `0x1467` and `0x440d`. Both next companions at row 1031 have the complete word `0x11cb`. It is this **earlier companion birth** that supplies a common polynomial. It takes one source period to turn it into a fully exterior predecessor at the next row 1031. [Census](source-census.tsv) · [First residence](COHORT.md)

## Exact arithmetic between changes of neighbors

Work over $\mathbb F_2[X]$ on a single bulk block. Bit $i$ of its word $W$ records the hole $3i$ physical cells left of its current rightmost hole. Set $U=1+X$. In an ordinary interval with stable group boundaries, the three effective operations on this block are

| Operation | Word after the operation |
| --- | --- |
| A full passage | $UW$ |
| A left cut | $W+X^d$, where $d=\deg W$ is the old leading hole |
| A right cut | $(UW+1)/X^r$, where $r$ is the old trailing run of holes |

At a shared cut the next surviving hole on the right is $3s$ cells beyond the erased hole. The integer $s$ is the first hole after the erased one in the right block's exact, left-anchored word. Likewise $r$ is the first nonzero exponent of $UW+1$. This identifies both replacements directly in the words. It also explains why a table storing just the original birth clocks loses information about later replacements.

Write $F$ for the number of full passages in the table, $Q$ for the number of right cuts, $A$ for the sum of retreats of the surviving left predecessor, $B$ for the sum of the block's left spacing parameters, $\Gamma$ for the sum of the block's right retreats, and $D$ for the sum of its right successors' spacing parameters at right cuts. Let its starting clocks be $(a,b)$, where a type-1 gap of $1+3k$ has clock $k$. Let $n_0=1+\deg W_0$ be the starting span. At the end of any such history the clocks and span are

$$
c_L=a+A+B-Q-F,\qquad
c_R=b+\Gamma+D-F,\qquad
n=n_0+Q+F-\Gamma-B.
$$

Only already-executed full passages count in $F$. A wait that never touches the block contributes nothing. The Lean theorem holds for every finite event list with these local rules. If the end is the ordinary preparation shape with preceding physical gap four and right gap one, one has $(c_L,c_R)=(1,0)$ together with

$$
F=b+\Gamma+D,\qquad n=n_0+a-1+A-\Gamma=n_0+b+Q+D-B.
$$

There is a separate polynomial condition. Use the initial right endpoint as a fixed coordinate, and let $\Gamma_e$ be the cumulative right retreat through event $e$. Let $t_e$ count the factors $U$ applied **strictly after** the edit at $e$. Expanding the three rules inductively yields

$$
X^\Gamma W_{\mathrm{now}} =
U^{F+Q}W_0
+ \sum_{e\ \mathrm{right\ cut}} U^{t_e} X^{\Gamma_{e-}}
+ \sum_{e\ \mathrm{left\ cut}} U^{t_e} X^{\Gamma_e+d_{e-}}.
$$

The right-cut correction is at the old anchor and is added after the pass. The left-cut correction is the removed monomial at its physical coordinate. On a packed target substitute $W_{\mathrm{now}}=1+X+\cdots+X^{n-1}$. The two conditions then constrain the same actual sequence of retreats, spacings and edit positions.

If a block changes labels at a merge, write the surviving contributions in a common physical coordinate before taking their sum. The disjoint output supports make that sum exact. A marker or token write is a finite edit at its actual coordinates, but its occurrence and the resulting clocks require the raw rules. The Lean clock identities start afresh when the two neighbors change. [Clock identities](HistoryClocks.lean) · [Cut and token rules](../696-campaign-2026-11-28T0231/DEEP-CHAINS.md)

## Replay and evidence limits

The census reruns the established independent packed engine through the same two already-studied source periods, ending after 2,815,420 trips and 4,161,556,628,850 raw-equivalent steps. A separate scan identified 576,713 ordinary, non-blip folds with both contact holes strictly left of the current cut. For these folds it found no packed bulk input on the left of the fold and no touched singleton right side. The counts exclude visible pulses and token/blip turns. This is a finite observation. The replay and the 119-cell raw anchor have separate evidence levels from the kernel-checked equations. [Replay](source_census.cpp) · [Waiting census](waiting-audit.txt) · [Verification](verification.txt)
