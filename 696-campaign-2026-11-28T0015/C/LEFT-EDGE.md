# #696 — The first change of zero alignment at the moving left edge

The first off-lane zero approaches a **fixed** predecessor in steps of three, until it becomes a delimiter or starts a token. The depth at which this can first happen therefore grows during each countdown. A delimiter can expose a new predecessor much farther left. Its exact replacement can be read from the untouched right tail. These statements hold for every tape under the trip hypotheses below.

On blank, step 67 has two newly born isolated ones. The immediate shallow trip erases the first one and leaves the second at the same absolute position. The second one is reached at step 82 in F reading 1. A synthetic tape agreeing with the reachable step-36 tape through the birth site gives a safe first F contact followed three steps later by F reading 0. Thus the first-contact lemma is insufficient to certify the rest of the chain.

## Setup and provenance

At a trip boundary A scans a fresh zero at absolute coordinate `l`. A **shallow trip** starts with `00`. In three transitions it changes the two old cells to `11`, reaches `l−1` in A and leaves all other cells to their right intact. A **deep trip** starts with `01`. A normalized successor is the next deep start after a completed deep trip, with the intervening shallow trip taken if required. The blank run numbers its initial shallow trip `−1`, followed by trip 0.

The input to the proof is the coordinator's length-preserving atom law for a completed scan to a B0 delimiter and its return. `Y_n = 1^n0` for `n≥2`, `T = 101`, and `r = 1` iff the next atom is `Y_2` or the next event is the delimiter. The old marker becomes 1 iff the first atom is `Y_2`. A `Y_2` leaves `11r`, `Y_n` with `n≥3` leaves `1^(n−3)011r`, and `T` leaves `11(1−r)`. The delimiter is written 1. The return ends one cell left of the old marker. This note projects that law onto the left prefix. The analogous sweep and token laws and the observation about short-lived left chains are in Explorer. The pinned tree and the current cached upstream HEAD tree for this machine both read `8dc0cbabb847b8133bf0c4bf184c856ae36b0829`. [Pinned Explorer analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L246-L328)

## 1. Normalize the marker before following a chain

**First-run induction.** From blank, every deep trip has a first run of at least two ones, up to and including the start of a trip that might halt. Assume a current deep trip starts with `0Y_n` and completes under the atom law.

- For `n≥3`, the next start is `00 1^(n−3) 011r …`. The unique immediate blip gives the next deep prefix `0 1^(n−1) 0 11r …`. The first run shrinks from `n` to `n−1`, the first zero after it moves left three in absolute coordinates, and the following run starts with two ones. At `n=4` the intervening tape has an isolated one at offset 2. The blip writes the zero immediately to its left to 1, so the isolate is gone before a deep scan can use it.
- For `n=2`, take the maximal initial block of `k≥1` consecutive `Y_2` atoms. If a different atom follows the block, its first `k−1` members output `111` and the last outputs `110`. Together with the old marker, the direct deep successor starts `0 1^(3k)0`. If a delimiter follows, it and all `k` atoms output ones, giving at least `3k+2` ones after the fresh marker. The tail may extend that run. Neither case needs a blip.

The initial blip on blank gives `011`, providing the base case. This also proves there can be at most one blip between successive deep starts. In the `Y_2` case the next run can still be a singleton. For example, a following `Y_4` outputs `1011r`, exposing a token just after the new `1^(3k)0`.

## 2. Exact countdown and reset

At a deep start let `b` be the first zero after the leading run, and let `λ = b mod 3`. Let `q` be the first zero to the right of `b` outside residue `λ`, and `a` the last zero before `q`. These are absolute coordinates. The finite-support tape ensures `q` exists. Between `b` and `a` every pair of successive zeros has a positive distance divisible by 3, so there is an ordinary atom of length `3m+3` between them, for some `m≥0`. Let `g=q−a`.

**Scanner prefix.** All atoms through `a` are ordinary. The scanner reaches `a+1` in B with the tape there and farther right unread. Thus the earliest F contact is at or to the right of `a+3`. For `g=1` the scanner goes into the return at `q` without invoking F. For `g=2` its first F reads the old cell `q+1`. For `g≥4` the next atom is `Y_(g−1)`, which the raw scanner crosses without F. These are all possible `g` because `g` is 1 or 2 mod 3.

**Successor theorem.** Suppose this trip completes under the atom law. Write `b'`, `a'`, `q'` for the values at the normalized successor and consider the same absolute coordinates on both tapes.

| Input case | Exact update or bound |
| --- | --- |
| `g≥4` | `b'≡λ mod 3`, `a'=a`, `q'=q−3`. Thus `g'=g−3`. |
| `g=2` | A completed trip requires the first T to read a 1 in F. Then `b'≡λ mod 3`, `a'≥a`, and `q'>q+1`. |
| `g=1`, some ordinary run through `a` has at least three ones | Let `h` be the end zero of the last such run. Then `b'≡λ mod 3`. `q'` is the first off-lane zero in the untouched tail strictly right of `q`. `a'` is the last on-lane zero in that tail before `q'`, or `h−3` when there is none. |
| `g=1`, all runs through `a` are `Y_2` | The entire written portion after the fresh marker is ones. `b'` is the first zero strictly right of `q` in the untouched tail, and its residue is the new alignment. |

**Proof.** For each ordinary atom terminating at `z≤a`, an output zero can occur only at `z` (if `r=0`) or at `z−3` (if the run has at least three ones). Every such position has residue `λ`, even for the initial run whose start lies next to the moving marker. Normalization changes only the marker and introduces the fresh zero, so it leaves those output zeros fixed. Each branch follows by applying the law to the first event after `a`.

1. If `g≥4`, `Y_(g−1)` forces the preceding atom's final bit to 0 at `a`. Its own first zero is at `q−3>a`, so `a` witnesses the old alignment, and there is no intervening zero. In particular `g=4` becomes `00`, whereas `g=5` becomes `0101` at `a..a+3`.
2. If `g=2` and the scan succeeds, `T` also forces the preceding atom's final bit to 0 at `a`. Its own output on `a+1..a+3` is `11(1−r)`. The only possible zero there has residue `λ`. Nothing to its right can have an output left of `a+4` because the atom map is length preserving.
3. If `g=1`, the delimiter and the final bit of its preceding atom both output 1. All atoms after the run ending at `h` are `Y_2`, so their final bits also output 1. The run ending at `h` has its forced zero at `h−3` and its final bit outputs 1. Hence `h−3` is the last written zero, and all positions after the delimiter are untouched. When no `h` exists, every initial atom outputs `111` and the marker outputs 1, so the untouched tail supplies the new first zero instead. ∎

For any consecutive normalized trips with `g≥4` and successful completion, this proves an induction with a fixed `a` and `q_i=q_0−3i`. Its terminal gap is 1 or 2 according to the original residue. A successful gap-2 trip also keeps the predecessor at or to the right of `a`. Since the fresh marker moves left at every trip, the protected distance `a−l` increases by at least one outside delimiter resets. This is a lower bound on where an F-triggering atom can begin. It does not predict the positions of chains farther right.

## 3. The gap-5 birth has a safe first contact

When a gap of five shrinks, the offending old `Y_4` outputs `1011r` on `a+1..a+5` and the predecessor at `a` stays 0. The new scan must reach `a+1` in B via ordinary atoms. It reads 1 in F at `a+3` and reaches B at `a+4`. The bit `r` and the first output cell of the following atom control the immediate second F contact.

- Old `Y_2` or delimiter next. Then `r=1` and B sees `11` on `a+4..a+5`. The initial token chain has only one F contact.
- Old `Y_3` next. Then `r=0` and the first output of `Y_3` at `a+6` is 0. B reads `10` starting at `a+4` and F halts at `a+6` on the second contact.
- Old `Y_m` with `m≥4`, or old `T`, next. Then `r=0` and that first output is 1. The immediate second contact is safe. Further contacts require the following bits.

This is a left-prefix birth test for the main raw scanner. The countdown proof needs only the atom law and three-cell alignment. The safe-contact and halting checks use the #696 transition table. [Kernel witnesses](LeftWitness.lean)

## 4. Blank replay and private synthetic seeds

The independent raw replay completed 8,001 trips, including 3,557 shallow and 4,444 deep, through 34,871,331 transitions. It checked 4,443 adjacent normalized pairs, including exact untouched-tail reset coordinates. There were 2,631 countdown steps remaining ordinary, 904 ending at a delimiter, one ending at a safe first F, and one first-seam T clearing that seam. One delimiter cleared the entire initial aligned block and 905 exposed a later seam with the same alignment. Every observed decrease in `a−l` occurred on one of those 905 resets. The only gap-5 and gap-2 first-seam starts were trips 3 and 5. Later raw F contacts occur beyond the current first seam. [Raw replay](left_edge.py)

Within offsets 1–32 from the moving edge, 442 trip outputs created the offset-2 isolate. Three deep trips created an isolate farther right. All three deeper births led to a safe F contact. In two cases an earlier turn kept the isolate dormant for another deep trip. Distances in the table are from the edge at the trip start, and raw steps count executed transitions.

| Birth trip, starting step | Isolate offsets at the next boundary | Trip exposing the deeper isolate | Exact F read |
| --- | --- | --- | --- |
| 3, 36 | 2 and 7 | 5 | step 82, offset 10, `F1` |
| 7, 108 | 15 | 10 | step 226, offset 19, `F1` |
| 11, 258 | 23 | 14 | step 438, offset 27, `F1` |

At trip 3, `(l,b,a,q)=(-4,1,1,6)`. The output at step 67 starts `001011010111`. The blip writes the old leading `00` to `11` and preserves the deeper isolate at absolute coordinate 2. Trip 5 starts at step 70 with `(l,b,a,q)=(-6,-2,1,3)`, as predicted. The F contact at step 82 is at absolute coordinate 4. The old `Y_4` in trip 3 was followed by the delimiter, so the first chain has one contact. Section 2 is an induction over arbitrary completed normalized trips. The larger counts in this section are finite observations.

**Synthetic obstruction.** Relative to a private starting marker at coordinate 0, `011110111100` with a blank tail reproduces the reachable trip-3 local experiment. The synthetic `0111101111011100` replaces the following delimiter with `Y_3` and a delimiter, keeping the prefix through `0 Y_4 Y_4` fixed. A completes the first trip and its blip. The next deep scan reaches `F0` at synthetic step 59 at coordinate 11. This seed demonstrates why the prefix ending at the birth site cannot certify the chain. The blank replay above has its own starts and counts.

## Remaining interface

- Before each reachable gap-1 reset, characterize the first off-lane zero in the untouched tail and the aligned zero that will precede it. A reset can introduce a gap of residue 2, which counts down to a token, or expose a gap of two directly. An eventual residue-1 invariant at resets would remove first-seam tokens after the verified startup case, provided the same alignment persists. The finite replay gives one startup re-anchor and no proof of eventual behavior.
- For a reachable gap-2 start not made by the gap-5 countdown, certify `q+1=1`. For a gap-5 birth, use the next-atom test above and bound any remaining consecutive contacts. Both still need reachability restrictions. A successful first contact can be followed immediately by a halt.
- The safe prefix stops at the first possible token atom. The scanner may later find more atoms that enter F, including ones approaching the fixed right window. Neither exclusion requested for the full #696 campaign follows from this prefix result alone.

## Reproduction

Run from this directory. Each Python invocation has a 36-million-step and 45-second budget. The Lean file imports the campaign's existing raw model, without the separate large blank-anchor check. Its five theorems use symbolic reduction or kernel `decide`.

From this directory, run `python -B left_edge.py --trips 8000` and `python -B left_edge.py --synthetic`. The [repository build](../../README.md#build) checks the Lean file.

If the existing `RightCycle.olean` is unavailable, compile the owned `../../696-focus-2026-11-27T2353/RightCycle.lean` into this directory using Lean 4.34.0 with `--root=../../696-focus-2026-11-27T2353 -o RightCycle.olean`, then set `LEAN_PATH` to this directory. The unbounded prefix induction above is a written proof using the coordinator's atom law. The Lean file checks the three local raw consequences and two finite witnesses. [Verification output](verification.txt)
