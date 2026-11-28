# #696 first F episode after a gap of two

Let the scanner actually reach B on the 1 between two consecutive holes at
coordinates `q−2` and `q`. Here a hole is a tape 0. B1 and D0 then put it in F
at `q+1`, with all cells from there onward unread. Let S be the maximal
consecutive block of holes starting at `q` with the same residue modulo 3.
Write `g` for the distance from its last hole to the first hole of the next
block. Thus `g mod 3` is 1 or 2. Call S packed when every interior inter-hole
distance is 3, including the singleton case.

**The episode halts exactly when S is packed and g = 1.** The episode ends at
the first F0, B0 left turn, or D1 return to ordinary control. Applying the
result to a whole run requires establishing that the scanner reaches this
B boundary.

| Geometry | First ending event |
| --- | --- |
| S is packed and `g = 1` | F0, undefined transition |
| S is packed and `g = 2` | B0, returns left in C |
| An interior distance in S exceeds 3 | D1 at the first such break, continues in A |
| S is packed and `g ≥ 4` | D1 at the next-block gap, continues in A |

Let `k` be the number of initial distance-three gaps within S. The raw
episode sees `110` once per such gap. F1, B1 and D0 write `000` and advance to
F three cells farther right, so after `3k` transitions it is in F at
`x = q+1+3k`. The next unread hole is at distance 1, 2 or at least 4 from the
last packed hole. At distance 1 the unread word starts with `0`, so F0 is
undefined at `x`. At distance 2 the word starts with `10`. F1 and B0 make
`01` there and put C at `x`, two transitions after the last F arrival. At a
distance of at least 4 the word starts with `111`. F1, B1 and D1 make
`001` and put A at `x+3`, three transitions after that arrival. An interior
break has distance at least 6, so it always takes the D1 branch. The
next-block gap cannot equal 3 because it changes the residue.

## Lean and replay

- [FirstFEpisode.lean](FirstFEpisode.lean) checks the raw transition cases
  against the existing #696 table and composes the three-step passage by list
  induction. The list `extras` encodes the interior distances as `3(e+1)`.
  `first_end_from_block` gives the exact step count and head position.
  `FirstEnd.unique` enforces the episode boundary. The three
  `first_f_*_iff` theorems give the classifications at F.
- `from_raw_gap_two` connects the initial B1 and D0 to the exact ending
  result. `raw_gap_two_halts_iff` gives the criterion directly at that B
  boundary. Its cell-key equality describes the physical right tape and
  allows the wall or `q` to lie in the implicit blank tail. The same
  `raw_gap_two_end_iff_outcome` interface gives the B0 and D1 cases using
  `turn_outcome_iff` and `ordinary_outcome_iff`.
- [replay.py](replay.py) runs six short synthetic inputs independently of
  Lean. One ends the episode in A via D1 and then halts at a later F0, which
  illustrates the scope of the safe exit. The examples include an implicit
  blank wall and test the F contact positions, final instruction, step count
  and final head position. From the all-blank start, the first F appears at
  step 82, with `q=3`, `S={3}` and `g=5`. D1 ends the episode at step 85.

Use these commands from this directory.

```powershell
python -B replay.py
```

The [repository build](../../README.md#build) compiles the dependencies and checks the listed theorems in the kernel. The core
classification uses `propext` and `Quot.sound`. The implicit-blank lift also
uses `Classical.choice`.

## Provenance

Explorer already proves the sufficient danger pattern at a reached token
entry and describes the token scan across `110` and its ordinary exit. This
sidecar independently checks the raw steps, gives the iff in zero-gap
coordinates, and separates and times the first B0 and D1 exits. The source
used for comparison is pinned to `51eea2e1bb7b763e17e8f470546b6b12f76cd447`.
Explorer HEAD `7a76017c0348cb7cad8bfcee32d7abd5b40fb6fe` had the
same #696 subtree when checked on 28 November 2026.
[Explorer danger pattern](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L131-L140) · [Explorer token mode](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/51eea2e1bb7b763e17e8f470546b6b12f76cd447/holdouts/1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md#L268-L278)
