# Independent sample checks cited in the paper

These scripts were written separately from the Lean development and from the C++ trip simulator. The first three execute the transition table of #696 cell by cell and compare the result with a statement in the paper. `check_template.py` works on lane polynomials over GF(2). They use only the Python standard library and fixed random seeds. Run each script from this directory.

| Script | Seed | What it checks | Paper location | Recorded output |
|---|---|---|---|---|
| `check_transducer.py` | 1 | Return-pass outputs, marker cell and unchanged tail on 20,000 random trips with 0–7 atoms drawn from O_2…O_7 and T, random tail and random cells left of the marker | Remark "Independent check" in the machine section | `trials 20000 mismatches 0` |
| `check_steps.py` | 2 | The step count 4L−1−6k on 5,000 random ordinary trips with 0–8 atoms | same remark | `mismatches 0` |
| `check_stencil.py` | 4 | The ordinary stencil z'(p)=z(p)⊕z̃(p+3) with the delimiter boundary convention, on 5,000 random ordinary trips with 1–8 atoms; every cell from the marker to the delimiter is compared | same remark | `cells 128737 mismatches 0` |
| `check_template.py` | 5 | The identity U^(B+1) f_B = 1 for all B < 300, modulo X^200; then 20,000 random coefficient instances of the retreat statement with B ≤ 60, deg J ≤ 40 and random edits at exponents ≥ deg J | Paragraph after the template theorem (thm:template) | `template identity failures: 0` / `retreat lemma tests 20000 failures 0` |

`check_template.py` tests the coefficient statement only. It does not model the tape geometry of left cuts, which is the subject of lem:protect and of the gap-four hypothesis in thm:template.

`sim696.py` is the plain raw simulator used for spot checks of checkpoints during the review.

## Review checks (28 November 2026)

| Script | What it checks | Recorded output |
|---|---|---|
| `check_counterex.py` | The reviewer's input with holes {8,11,18,24,30,31,34,37,44,47,50}: at step 96 the block is [15,18,21,24,27] with next hole 34 (clock 2, first mismatch 2 < deg J = 4); at step 520 it is the packed block [24,27] with preceding hole −1 and wall 28; at step 639 the single hole 21 remains | lines for steps 96, 520 and 639 |
| `check_singletons.py` | The three local ways an ordinary trip leaves a single hole as a whole block: left cut of a two-hole block (preceding gap 10), right cut of a packed block behind gap seven (preceding gap 4), leading-edge marker correction (no predecessor) | three lines with `alone True` |

Both scripts execute the raw transition table and are independent of [review_examples.py](review_examples.py), which checks the same cases with the atom interpreter of `696-campaign-2026-11-28T0015/check_trip.py`.

The reviewer check accepts the optional snapshot paths described in the [repository README](../../README.md).
