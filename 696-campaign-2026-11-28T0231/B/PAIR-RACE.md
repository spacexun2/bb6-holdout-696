# #696 paired-reset audit

A joint reset determines the first local fold as long as its exterior markers follow the ordinary sweep rule. The next race can have opposite winners from the same paired root once a fold erases one of those markers. The missing input is whether the exterior block has another hole and how its spacing compares to the remaining middle clock.

The unbounded claims below use #696's ordinary-trip rule. Explorer supplies the cell update and the clipping rule for neighboring blocks. This audit derives the two-block race and constructs the competing synthetic family. For #696, the pinned commit and the remote HEAD checked for this report have the same subtree, `8dc0cbabb847b8133bf0c4bf184c856ae36b0829`. [Pinned Explorer analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md)

## 1. First-fold lemma for two bulk blocks

At a normalized deep start, consider adjacent blocks `L,R` of physical zeros, each on its own mod-3 lane. Write their endpoint intervals as `[a,b]` and `[u,v]`. Let `α < a` and `β > v` be their immediate exterior holes, called markers here. The fresh left blank is strictly left of `α`. Suppose the three inter-block gaps have lengths `1+3A, 1+3C, 1+3B`, respectively. At a new middle reset `C = c = r+s` if both blocks survive. A fold's coordinate is the first zero of its turning pair.

| Fold | Coordinate before any marker replacement |
|---|---|
| Left exterior fold | `α` |
| Middle fold, at the right end of `L` | `b` |
| Right exterior fold, at the right end of `R` | `v` |

An ordinary fold strictly left of `α−1` leaves the tracked region unchanged. An ordinary fold right of `v`, with all three clocks positive, passes both blocks. It keeps `α,b,v` fixed, moves `a,u,β` left by three cells, and multiplies both block words by `U=1+X` in their right-anchored lane coordinates. The three gaps shrink by three in the **same** pass. The ordinary stencil gives these endpoint movements: a positive inter-block gap has at least four cells. Its right-hand block's shifted left endpoint survives alone, and no other hole shifts into the remaining gap. The usual left-edge blip does not reach either block. [Prior endpoint calculation](../../696-campaign-2026-11-28T0015/B/TWO-WALLS.md)

Let `m = min(A,C,B)`. Discarding the trips that leave the tracked region unchanged, induction gives clocks `(A−i,C−i,B−i)` after `i ≤ m` full passes. If these `m` passes complete, the markers are preserved through the discarded trips, and the next visit reaches a due fold through an ordinary prefix, **the first fold is at age `m`**. Among ties the scanner selects the leftmost: left exterior, middle, right exterior. Before that visit none of the three gaps is consecutive. At age `m`, the first due gap supplies the first `00` the scanner can reach. This lemma makes no claim that the required passes or visit eventually happen.

An ordinary fold at `α−1` erases `α` before reaching either block and interrupts this race. A marker erasure, a merger, or a token edit that touches the tracked region also requires re-establishing its clocks. The left exterior fold at `α` can delete `L` if it is a singleton. If `L` survives, then its right endpoint and the whole of `R` are unchanged, so the middle and right clocks keep their current values. If the exterior predecessor survives too, the new left clock is its old right-end run length plus the spacing to `L`'s second hole in lane units. A middle fold ends the race. [Prior joint clock and survival conditions](../../696-campaign-2026-11-28T0015/LEFT-RESET.md)

### Right fold followed by a second race

Suppose the right exterior fold wins at age `k`. Then `k = B < min(A,C)`, since both other folds beat it in a tie. This trip fully passes `L` and right-clips `R`. Let `r_R` be the old consecutive right-end hole count of `R`, and let `s_E` be the distance in lane units from the erased `β` to the next hole of its old block. If that hole exists, the new clocks are exactly

`(A−k−1, C−k−1, r_R+s_E)`.

The two left gaps each shrink by three on the fold. Writing `G` for the old word of `R`, its new word in the old frame is `UG+1`. The first nonzero coefficient is at `r_R`, so the right endpoint retreats by `3r_R`. The replacement marker at `β+3s_E` is untouched by the fold. The new right gap is therefore `1+3(r_R+s_E)`. If the marker's block is a singleton, the replacement is in a new residue and this clock formula does not apply.

If the left seam does not win or interrupt the next race, the right fold beats the middle exactly when `r_R+s_E < C−k−1`. The middle wins equality. A second right fold with a `111` wall between `L` and `R` requires `r_R+s_E = C−k−2`, since the middle gap must then be four. This is the exterior comparison needed before testing whether the word of `R` is all `y` at that fold.

## 2. Exact synthetic collisions for arbitrarily large shared clocks

Choose `P = 2^h ≥ 4` and a multiple of nine `δ ≥ 3`. Start in A on a fresh blank at coordinate 0, with blank cells to its left. Define the following coordinates.

```text
b = 3P + 18
v = b + 1 + 3P
β = v + 1
K_j = β + 3(2P + δ) + j(3(P+1) + 1)    for 0 ≤ j ≤ P
```

Both tapes have holes at `0,5,b,b+1,v,β` and every `K_j,K_j+1`. Add one hole at `β+3s_E`, with `s_E = P−2` on the early tape and `s_E = P−2+δ` on the late tape. The other cells to the right of the head are 1 before `K_P+2`, and blank from there onward. The two tapes differ at just two cells.

1. The first deep trip is a real joint reset at `b`. Its clipped blocks are `{b}` and `{b+1,v}`, so `r=1` and `s=P`. The normalized successor has `L={b−3}`, `R={v}`, markers `5,β`, and clocks `(P+3,P+1,0)`. The pair's root type, `r,s,c`, endpoint positions, complete words and both cyclic9 signatures agree. The exterior marker block has the same endpoints, three holes and the same cyclic9 signature too. Its middle hole moves by `3δ` physical cells, a multiple of nine lane positions. For large enough `P`, the change lies outside any fixed-size samples at the exterior block's endpoints.
2. Both next deep trips fold at `v`. The two words in each tape become `L={b−6,b−3}` and `R={v−3}`. The erased `β` is replaced by `β+3s_E`. The new clocks are `(P+2,P,P−1)` early and `(P+2,P,P−1+δ)` late.
3. The unused cuts at `K_j` supply the full passes. The early tape uses the first `P−1`, and the late tape uses the first `P`. To verify this schedule, each next unused pair is still consecutive. At its right cut the new right endpoint of its left block is `K_j−3`. For `j=0`, the terminal hole `K_0` is separated from the other hole in its block. For `j>0`, the immediately preceding cut erased `K_{j−1}+1`, leaving `K_j` as the sole hole of this block. The marker after the right cut is `K_{j+1}`. It shares the lane of the erased `K_j+1` because their distance is `3(P+1)`. Each repaired gap has clock `P+2`, so it cannot be due again during the at most `P−1` later far passes. The intervening inter-block gaps stay of type 1, and same-block gaps are multiples of three. At the left edge the block ending at 5 is never right-clipped during these races. Its leading clip or blip leaves its right endpoint 5 intact and restores a normalized leading distance of at least three. So the first due fold in the tracked pair stops these passes, without an earlier fold or a token excursion. [Moving-marker calculation](../../696-campaign-2026-11-28T0015/LEFT-RESET.md)
4. In the **early** tape the next local fold is at the right of `R`, at `x=v−3`. The middle has age 1, so the wall immediately left of `R` is `111`. After `P−1` passes, the singleton from step 2 has become `U^(P−1) = S_P`, where `S_P = 1+X+…+X^(P−1)`. This identity follows from `US_P=1+X^P=U^P`. The cut gives `US_P+1=X^P`, a singleton at `x−3P=b−2`. The left exterior clock at the second right fold is 3 and drops to 2, so the next deep trip folds at the middle, `b−3`, and consumes that singleton. The next surviving hole on its right is `β`. Indeed the component of the third block starting at `β+3(P−2)` became another `S_P` after `P−1` far passes. The independent `K_0` component cannot overlap it, since even on the late tape `K_0−(β+3s_E) = 3(P+2)`. The fold at `x` removed the leftmost hole of that `S_P`, leaving `β` as its first survivor.
5. In the **late** tape the next local fold is at the middle, `b−3`. The word of `R` has had `P` passes, so `U^P=1+X^P` gives holes at `x` and `b−2`. The fold clears `b−2` and `R` survives. In both tapes `L` has had `P+1` passes since the joint reset when the middle folds. Its word `U^(P+1)=1+X+X^P+X^(P+1)` has a two-hole right-end run, so its new right endpoint is `b−9`. The early tape leaves a type-2 gap `(b−9,β)` of length `3P+11`. The late tape leaves a type-1 gap `(b−9,x)` of length `3P+7`.

This is a closure failure for arbitrary machine-valid joint-reset roots under the stated projection. The original root determines the first winner in both tapes. The difference is which block gets the next right fold after the marker swap, and whether a singleton is then deleted. The seeds are private finite tapes. Their reachability from blank and their eventual halting behavior are unestablished. The type-2 gap is a loss of the orientation guard.

## 3. Exact witnesses and the reachable obligation

For `P=4, δ=9`, the joint reset completes at step 111 in both tapes and its blip gives the common paired root at step 114. The first right fold is at coordinate 43. After its blip, at step 276, the old outside marker 44 has become 50 or 77.

| Tape | New clocks | Next local folds | Middle fold starts | Right block at the middle fold | Outgoing gap |
|---|---|---|---:|---|---|
| Early | (6, 4, 3) | 40, then 27 | 1,636 | {28} | (21, 44), type 2 |
| Late | (6, 4, 12) | 27 | 1,988 | {28, 40} | (21, 40), type 1 |

The Lean kernel checks both raw trip lists through those middle folds with no F state, the common root, the exterior cyclic9 collision and the exact hole sets before and after the middle folds. The unbounded lemmas and construction are written proofs. Independent Python replay checked five pairs, for `P=4,8,16,32,64`, using 3,938,506 raw transitions in total. [Lean witness](PairRaceWitness.lean) · [Independent replay](check_race.py) · [Verification log](verification.txt)

The next reachable question is whether the right marker's lane survives a right-first fold and how `r_R+s_E` compares with `C−k−1`. To exclude the specific singleton preparation here, it is enough to exclude `r_R+s_E=C−k−2` for reachable, uninterrupted second races with the matching all-`y` word. A constraint tying the reachable outside marker replacements to the middle clock would address this gap. Enlarging the two tracked signatures cannot distinguish tapes whose complete two words already agree.

## Reproduction

Run from this directory. The Python command wraps the replay in an 85-second timeout. The replay also enforces a shared 60-second deadline and a 35-million-transition cap across its seeds. Lean imports the existing raw transition model.

Run `python -B check_race.py` from this directory. The [repository build](../../README.md#build) checks the Lean witness.
