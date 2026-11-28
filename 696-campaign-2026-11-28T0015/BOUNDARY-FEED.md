# #696 — The late right boundary as a periodic input with exact interruptions

The conditional 121-cell graph has a transient and one recurrent cycle. If a trip reaches the cut, the next recurrent vertex, right growth, exit state, and cells ceded to the exterior are independent of which admissible entrance was used. Starting at vertex 5, the active cycle is `5, 7, 8, …, 18, 6`, then 5 again. Growth occurs at 18 and 6, by two cells each time. Both events cede `11`, so they shift the left coordinate by two without introducing a hole in either ceded cell. The transient at vertex 4 can instead cede `01`. The graph and the raw output packet are separate kernel-checked tables. The word in the actual tape still has to meet the ordinary-entry hypotheses. [Cycle](wide/Oriented121.lean) · [Packets](wide/RightPackets.lean) · [Entry hypotheses](RIGHT-WINDOW.md)

## Exact exterior update

Let $P$ be the 121-cell cut. Record the holes in the old exterior as $L(X)=\sum_{j\ge0} z(P-1-j)X^j$, where $z=1$ for a physical tape zero. All statements can be read modulo $X^N$ for the $N$ cells nearest the cut, provided the band lies to the right of the fresh left marker. Write $Q$ for the first `00` reached by an ordinary turn.

For a recurrent active visit the 121 table has $Q\ge P+2$, except at vertex 12 where $Q=P+1$. The ordinary #696 update on the exterior is then

```text
L' = X^g ((1+X^3) L + J),
J = z(P+2) + z(P+1) X + z(P) X^2,
g = 2 at vertices 6 and 18, and 0 elsewhere.
```

The constant term of $J$ is set to zero in vertex 12, since the update reads old holes only through $Q=P+1$. The first three interior bits are the only input from the window needed by the exterior stencil. Multiplying by $X^g$ rebases the result at the new cut. The two new exterior cells are both ones at recurrent growth, as checked by `packet_table`. The A and D visits at vertex 12 have the same output packet and first `00`. [Ordinary raw rewrite](B/TWO-WALLS.md#2-696-connects-the-two-clocks) · [Turn interface](wide/Oriented121.lean)

For a shallow turn $Q=P-d$, $d\ge2$, the cut stays put. If both $Q$ and $Q+1$ are to the right of the left marker, the exact edit of the same band is

```text
L' = L + X^(d-2) + X^(d-1) + X^3 [L]_(>= d-1).
```

The two monomials clear the two old holes. The bracket keeps just the coefficients at exponents at least $d-1$. A turn with both edited cells outside the band fixes it, including the forced left blip when it lies strictly outside the band.

## Consequence and evidence

Compose the 14 active maps from vertex 5. On any band fixed by each intervening shallow trip, the net map is

```text
L' = X^4 (1+X^3)^14 L + H,
support(H) = {4, 5, 7, 10, 16, 23, 26, 32, 35, 38, 41, 44}.
```

Use the same width in consecutive moving frames, taking all expressions modulo $X^N$. The fixed forcing term follows from applying the 14 maps to zero. Lean checks the numeric result and the three-bit input rule's boundary guard. Replaying the blank trajectory through step 34,871,334 checks the active map on 90 recurrent visits and the shallow map on 3,939 late visits, for band widths 3, 6, 9, 18, 32 and 64. Six complete active cycles occur in this trace. Only one is uninterrupted on width six. None is uninterrupted on width nine. The phase of the right input thus gives a fixed periodic forcing, and the geometry of the intervening first pairs determines distinct edits that must be included in a proof of the left side. The replay and the affine calculation take seconds. [Kernel arithmetic check](wide/BoundaryFeed.lean) · [Verification script](boundary_feed.py)

## A closed nine-cell band at the recurrent cut

Track the nine exterior cells jointly with the recurrent vertex, beginning from `(5,2)` at trip 4058, step 9,224,817. The mask 2 denotes a single hole at $P-2$. A raw simulator and the independent complete-trip transducer agree on the full 130-cell starting word and its coordinates. The projection has four possible kinds of event under the ordinary-entry hypotheses.

1. A turn strictly past the far left end of the band leaves every tracked bit fixed.
2. A turn with its second zero on the first band cell clears that cell and leaves the others fixed. This edge is admitted whenever that cell is a hole, regardless of the hidden predecessor.
3. A turn in the band must be at its first visible pair. Apply the shallow formula. An earlier turn outside the band is still allowed on that row.
4. An active visit is possible only when there is no pair in the band. All recurrent first window cells are 1, so no omitted pair straddles the cut. Apply the active formula and advance the right vertex. The 121 table makes this step independent of the admitted entry state.

Keeping all these choices gives 60 states and 60 listed non-stutter edges. Every target is in the table. Each state also has oriented visible exterior gaps through the first interior hole. In vertex 12, with no earlier visible pair, the only band masks are 0, 16, 18 and 144. A turn there ends the right-clipped block at $P+1$. A newly written singleton with a left neighbor close enough to delete it before its first full pass would require a block of packed holes at spacing three from $P+1$, then a predecessor at distance four from the last packed hole. The four masks exclude this shape including when the rest of the tape is arbitrary outside the band. The Lean hidden-tail lemma proves the last implication directly. A singleton produced with a larger left gap needs a full pass before it can be deleted from the left. The second hole of its right neighbor survives this cut, so it also has no immediate second right cut. The certificate applies during the recurrent ordinary-entry regime. A prior bad left gap that breaks that regime is part of the remaining left-side proof. [Kernel induction and hidden-tail lemma](wide/BoundaryGuard.lean) · [Data and dual replay](boundary_guard.py)
