# #696 — Extending the exterior model by one cell

Let the old exterior band have width $N\ge5$, indexed from its rightmost cell with index zero. Let $x_j$ be its hole indicators. Attach one new cell $e$ at index $N$. The distance variable $d$ for a shallow turn is the distance from the 121-cell interior cut to the left zero of the pair. The current inner phase determines whether an active visit grows by $g=0$ or $g=2$. The growth formula uses the first three inner bits. [Right boundary and growth](RIGHT-STATIONARITY.md)

## Exact transition of the added cell

| Event in the larger band | Projection to the old band | New added bit |
|---|---|---|
| A shallower pair ends on the new farthest cell | stutter | zero |
| The new cell and the old farthest cell are both holes, and this cross pair is reached | erase the old farthest cell | zero |
| A visible old-band pair at distance $d$ is reached, without an earlier pair at the new edge | ordinary shallow step at $d$ | $e+x_{N-3}$ if $d\le N-2$, else $e$ |
| An active visit with $g=0$ and no intervening pair | old active visit | $e+x_{N-3}$ |
| An active visit with $g=2$ and no intervening pair | old active visit | $x_{N-2}+x_{N-5}$ |

The first row is possible whenever the new bit is a hole and the outside is unconstrained. The second row is the unique lift of an old fringe erasure and is mandatory before any active visit unless a shallower event clears the new hole. Earlier outside events may still stutter. Below the new cell, all non-cross actions have exactly the smaller band's outcome. The stencil takes only lower indices and the cut-off mask preserves lower-index agreement. The two active formulas read the additional bit directly from $(v+X^3v+J)X^g$. Since $N\ge5$, the three-bit feed has no direct term at either additional index after either growth. For a shallow pair the shifted term can reach index $N$ only when its source $N-3$ is among the swept cells, equivalently $d\le N-2$. The Lean lemmas prove the unbounded bit identities and the lower-band agreement. Finite tests compare the complete permitted moves on 113,792 width/phase/mask cases. [Lean bit identities](BandExtension.lean) · [Reproducible lift](band_extension.py)

## Trial of a finite observational quotient

Each exact base state can be observed using its right phase, its **farthest five band bits**, and the residue of the distance to the nearest hole from the next outside position. Label old shallow actions by whether they reach the last cell, the next cell, or earlier, so that the labels rebase under extension. The five bits determine every input in the table above. Hidden base states with the same observation can be merged for a conservative attempt at an inductive certificate.

Using an exact base graph, a single lift of the resulting quotient stays oriented at all nine tested widths from 9 to 384. The merged union of the nine base quotient graphs also survives one lift under the sampled beginning states, using 311 product states with the five-bit observation. Reusing the resulting quotient at every further width loses the order of earlier shallow actions and permits a type-2 gap by width 102 from the exact width-96 base. The separate exact graph has no type-2 gap at any of the larger certified test widths, so the failing path is evidence about the abstraction.

Keeping the next three or six levels of possible labeled actions postpones the failure to widths 108 and 117. Keeping the active-visit counter up to 896, then merging later visits by phase, postpones it to width 108 with five bits or width 111 with nine bits. At width 384, 32 rounds of refinement of the exact transition graph retain all 17,432 original states. These are bounded search results. They identify the missing information as a correlation between successive histories, even after retaining the active index. Treating the one-cell rule as a product with a richer language of histories remains possible, with the seed and any divergence specified explicitly. [Quotient experiments](band_quotient.py)

## The moving left marker at arbitrary width

The fixed-band model assumes the fresh marker stays left of its band. To extend an entire normalized row, pad its left side by **virtual ones**, from the marker $h$ leftward. Equivalently put $\widehat z(p)=0$ for $p\le h$, and use the physical hole indicators otherwise. Let $f$ be the first hole in the body, with $f\ge h+3$. An ordinary deep trip stops at the first turning pair $Q,Q+1$. The new padded row after normalization is

$$
\widehat z'(p)=\widehat z(p)
+[p+3\le Q]\widehat z(p+3)
+[p=Q]+[p=Q+1]+[f=h+3][p=h].
$$

Every term is a bit and addition is XOR. For $p>h$ this is the ordinary physical stencil. At $p=h$ the only possible virtual shifted hole comes from $f=h+3$, so the final term suppresses it. If $f>h+3$, the forced short normalization writes ones at the old marker and preceding cell. No ghost hole can occur farther left, since the first old hole was at least three cells to the right of $h$.

The new head is $h-1$ for $f=h+3$ and $h-2$ otherwise. If the right cut grows by $g$, the distance from that cut to the marker increases by $g+1$ or $g+2$. The exact raw head displacement and the short normalization are proved in Lean for arbitrary complete trips that start with an ordinary atom. The padded ordinary stencil has been independently checked on 4,381 full rows through step 34,871,334, with 878 leading corrections and 3,503 forced short normalizations. A token trip uses the first-episode rules instead. [Raw Lean normalization](LeadingMarker.lean) · [Full-row replay](ghost_tape.py)

This gives an exact moving-boundary parameter for an arbitrary-width proof. The fixed-band safety proofs apply while the head is outside their band. The additional one-bit rule at the marker is explicit. Global closure still needs a constraint on the histories that deliver the next exterior hole to the relevant joint reset.
