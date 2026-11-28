# Rule 102 — A nine-bit signature that survives cuts

A short sample next to a wall can reject an all-y word, but a rebase after clipping can expose new unsampled cells. This signature uses all the holes, folded modulo a fixed number of lane positions. It updates exactly after a cut without recovering any missing coefficients. The algebra applies to any Rule 102 system with the indicated endpoint writes. The clock and orientation hypotheses come from #696. [Endpoint and wall proofs](ORIENTATION.md)

## Exact update

For a hole polynomial $G$ over the two-element field, reduce $G$ modulo $X^N+1$. The coefficient at position $j$ is the parity of the number of holes whose lane exponents equal $j$ modulo $N$. It is an $N$-bit state. Use $U=1+X$.

- A full pass maps $G$ to $UG$. On the signature this is XOR with a one-place cyclic shift.
- A cut that deletes a single old hole of exponent $p$ flips bit $p\bmod N$. The leading marker clip of a full pass adds $X^{\deg G+1}$. The right clip of a full pass adds 1.
- Rebasing by $r$ lane positions is just rotating by $r\bmod N$, with the sign determined by the direction of the rebase. Nothing beyond the original signature is needed. Alternatively use an absolute lane origin and flip the known absolute endpoint residue at each cut. This avoids rebasing the signature at all.

If a right cut of a block and the left deletion of its next block occur together, the two signatures update at that same event. The shared new gap, when both groups survive, is $1+3(r+s)$. To begin a prospective right-turn epoch on the first group with gap difference three requires its old left gap to equal $4+3(r+s+1)$. To begin the analogous epoch on the second group requires its old right gap to equal $3(r+s)-2$. Those are applications of the two-wall clock relation, not additional assumptions on the tape.

## Testing an epoch once

For a stable two-wall epoch with starting span $n$ and right gap $D_R=1+3t$, a potential dangerous right break behind a wall of three ones occurs at age $t$ when $D_L-D_R=3$. A sufficient rejection condition is

$$
\sigma_N(U^t G)\ne \sigma_N(S_{n+t}), \qquad S_m=1+X+\cdots+X^{m-1}.
$$

A full pass increases the current span by one, multiplies the signature by $U$, and decreases $t$ by one. The projected comparison is therefore exactly unchanged. Shallow steps that preserve both markers leave it unchanged too. Use the comparison once when an epoch is established, and check it again only when a cut or marker replacement creates a new epoch.

For $N=9$, $X^{64}=X$ in the quotient and $U^{64}=1+X^{64}=U$. After a first full pass, the signature has period dividing 63. The signature of a solid run has period dividing 18, two complete wraps. Thus the test uses nine bits, the projected span modulo 18, the nonzero age modulo 63 (with age zero distinct), and the integer geometry deciding whether the two wall clocks can line up. The period and preservation statements for unbounded pass counts are checked in Lean. [Lean signature proof](Rule102Cyclic9.lean)

## Blank-run results and exact counterexample to independent anchors

In the late replay through 34,871,334 raw steps, 424 actual bulk turns can meet the geometric test. Modulo 8 leaves one collision. Modulo 9 rejects all 424, as does the pair of moduli 3 and 8. A forward census additionally checks all 424 distinct matching-geometry epochs seen to the left of the protected region, before knowing whether the predicted turn will be reached. No projected modulo-9 signature matches the solid target. The lemma is exact. The absence of matches is a finite observation about the blank run. [Checksum census](cyclic_signature.py) · [Forward epoch replay](trace_wall_roots.py)

The comparison is **not preserved at arbitrary reset anchors**, even if the actual late 121-cell word is installed on the right and the full joined orientation guard holds initially. An explicit private seed has the translated late window at cut 45, with the left head −82. Its left block to be clipped is $G=1+X+X^{10}S_8(X)$, whose old left and right gaps are 28 and 1. At time zero none of the examined left blocks has a matching prospective signature. After the first 265 raw steps the new block from −54 to −6 has seven full passes to contact and its signature matches the solid word of length 24. It reaches that solid word at the specified right cut at step 5,127. By step 5,378 a later turn has joined positions −82 and −2 as a type-2 gap. This is exact raw evidence that a guard on each existing epoch, even combined with the late right graph, needs a separate reachability constraint on the creation of new epochs. The two starts are private, and the result does not assert that this seed halts. [Kernel-checked synthetic case](wide/SyntheticGate.lean)

A fixed signature cannot be equivalent to a full all-y check over arbitrary words. Two changes in the same residue modulo $N$ cancel in the signature, including when they happen far from both endpoints. The next proof target is to constrain the *reachable pair* of new block signatures and the shared reset clock, starting with the two cuts feeding the left-cut ancestors.

