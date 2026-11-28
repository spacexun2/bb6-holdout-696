# #696 — Coupling the moving left seam with the neighboring block

The first off-lane hole can be tracked without reproducing the whole tape on every shallow trip. This note adds the polynomial update of the aligned left block and the exact duration of the next countdown after an ordinary turn deletes a seam. The setup and the absolute-position invariants are proved in [the left-edge analysis](C/LEFT-EDGE.md). The result applies to #696 using the raw atom law, and to another machine only if its marker, clipping, and fold laws agree.

## The leading clipped Rule 102 recurrence

At a normalized deep start let `l` be the fresh blank, `b` the first aligned hole, `a` the last hole in that same residue block before the first off-lane hole `q`, and `g = q-a`. Use `d=b-l` and a polynomial `G` anchored at `a`, with one coefficient for each step of three cells to the left. Thus `G(0)=1`. Set `U=1+X`.

For any completed trip with `g>=4`, through its possible following blip, `a` is fixed and `g'=g-3`. The left block obeys these exact laws.

| Condition | Left word and distance at next deep start |
|---|---|
| `d>=4` | `G'=UG`; `d'=d-1`. |
| `d=3` | `G'=UG + X^(deg G+1)`; `d'=3r+1`, where `r` counts the consecutive holes from the leftmost end of the input block. |

The right neighbor can contribute only as far left as `q-3>a`. Each old left-block hole contributes at itself and three cells to its left, cancelling wherever two contributions meet. This follows either by the raw atom law for the aligned runs (each output hole is at its original end or three cells before it), or by the ordinary Rule 102 law. If `d>=4`, its leftmost contribution stays strictly right of the marker. The forced blip then moves the new blank left by an additional cell and leaves the left block intact. If `d=3`, the shifted contribution lands on the old blank marker and is cancelled there. The top term is deleted. With `r` consecutive left holes, the new leftmost surviving coefficient is at exponent `deg G+1-r`, including the case when the whole old block is consecutive. The new blank is one cell farther left, giving `d'=3r+1`. The argument only needs the atom law in this prefix and a completed trip. It does not require that a later atom farther right avoid token mode.

**When a countdown first hits `g=1`.** The next reset can erase the entire old aligned left block iff this new row has `d=3` and its left word is all `y`. For a row just produced by the `g=4` case above, the equivalent condition on the preceding row is `d=4` and `G=1+X²+...+X^(2m-2)` for some `m>=1`. The clipped branch cannot yield `d'=3`, and `U(1+X²+...+X^(2m-2))` is the hole run of length `2m`. Conversely `UG` can be all holes only at even length, and its quotient by `U` has this form.

## A surviving neighbor fixes the next countdown length

At `g=1`, the ordinary sweep turns at the pair `a,a+1` and deletes both holes. Let `h=deg G` and let `r` count consecutive holes in `G` starting at its **rightmost** end. Before re-anchoring, the left block becomes

```text
UG + 1 + [d=3] X^(h+1).
```

The term 1 accounts for the right cut and the optional top term accounts for the left marker. If the polynomial survives, its first nonzero exponent is `r`. This follows from the initial run of r ones in G and the coefficient formula for multiplication by U. The optional top clip can only remove that first coefficient when it removes the entire output. Thus the re-anchored rightmost hole is `a'=a-3r`. Suppose the neighboring block survives deletion of its first hole `q=a+1`, with next hole `q'=q+3s`, `s>=1`. No untouched on-lane hole can intervene before it because it is the very next hole in that neighboring residue block. Normalizing a possible blip does not alter these positions. Therefore the next gap and number of full normalized passes to contact are exactly

```text
g' = 1 + 3(r+s),   passes to the next gap-one row = r+s.
```

This holds until that next contact provided all intervening deep trips complete. The passes need not include any shallow blip. In particular the first seam stays ordinary before the next contact.

For an **ordinary** trip that creates `g=1` by compressing a gap of 4, the neighbor either experienced a full pass or was clipped on its right. There is no turn inside its same-residue block. A full pass gives `UH` for its old word H, which has distinct nonzero endpoints and hence at least two holes. A right clip gives `UH+1`, which is a singleton iff H was an unbroken run of holes. Thus a newly reached first-seam contact can consume the whole neighboring phase only through the clipped all-y case from the two-wall analysis, subject to the ordinary-trip guard. [Two-wall lemma](B/TWO-WALLS.md)

A sufficient local induction is now explicit. Begin at a normalized start with the first gap 1 modulo 3. At each closing compression, preserve both the left aligned block and a second hole of its right neighbor. Then all future first-seam encounters turn in `B0` with no F generated there. This leaves two independent tasks: show that the true orbit avoids the alternating-left extinction pattern and the clipped-all-y right pattern, and control further-right events that the first-seam induction does not reach.

## Reproduction and a concrete obstruction

`python -B check_reset.py` tests the identities from the raw table through trip 8000, at step 34,871,334. Within this prefix there are 2,825 full updates of the left word, 711 leading clips, and 904 contact resets with a surviving next-neighbor hole. Of ordinary closing compressions, 706 fully passed the right neighbor and 178 clipped it. None of those 178 left a singleton. There was one startup reset deleting a singleton neighbor (trip 1 at step 12), and one startup reset consuming the old left alignment. Among the closing compressions checked, none met the alternating-left condition.

All remaining right suffixes cannot be admitted as free input in this argument. A small synthetic tape matches the actual trip-8 prefix through the two turning zeros. Number its cells from the old fresh blank. At length 80 its zeros in the listed interval are at `0,4,7,10,11,29,32,35`, the other cells through 79 are 1, and the rest are blank. The raw table gives the following complete counterexample to extending first-seam preservation to all such tails.

| Event | Synthetic executed steps | G as a binary mask | d | g |
|---|---:|---:|---:|---:|
| First contact | 0 | 7 | 4 | 1 |
| After the first reset and blip | 28 | 1 | 3 | 28 |
| Second contact | 2,813 | 53 | 3 | 1 |
| After the second reset | 2,864 | 15 | 7 | 13 |
| Third contact | 4,110 | 255 | 3 | 1 |
| New alignment after the third reset | 4,161 | 104769 | 38 | 4 |

Between contacts the clock runs for 9 and then 4 full normalized passes, in agreement with `r+s`. The mask 255 contains eight contiguous holes. At the third reset both end clips make its output vanish. The new absolute residue differs from the old one. This shows that two surviving wall clocks and a fixed true left prefix do not keep the left block alive for every continuation. The synthetic tape is outside the tested blank run. It demonstrates alignment loss, and the experiment makes no claim that this particular seed halts.

