# #696 — Transport of a protected right prefix across resets

Start in the ordinary oriented bulk regime of [696-60 through 696-63](../696-global-2026-11-28T1030/CLOCKS.md). A hole at lane distance \(i\) left of the right tip contributes \(X^i\). Work over \(\mathbb F_2\) and put \(U=1+X\). A root \(J_i\) is the word just after its own right cut, with right clock \(B_i\) and left clock \(A_i\). The following right cut has a positive retreat \(r_i\). A left clip of this block, at full-pass age \(a_{ij}\) with pre-clip degree \(d_{ij}\), erases \(X^{d_{ij}}\) and has leading replacement spacing \(s_{ij}\). Its predecessor retreats \(\rho_{ij}\) lanes. The block and the two walls survive throughout the asserted chain. No token, leading marker, or source paint edits the tracked bulk word. The cut's own final bulk multiplication by \(U\) is included in \(B_i+1\).

## What left cuts preserve

Fix the original physical coordinate of the right tip. In this frame the degree of the current leftmost hole increases by one at every bulk passage, including an own right cut, independently of the re-anchoring at that right cut. At a left clip the degree decreases by its spacing \(s\). The left wall starts at clock \(\rho+s\), because the same clip also retreats the predecessor by \(\rho\). It takes exactly that many bulk passages to reach the next left clip at the same wall. Thus two consecutive erased physical degrees differ by **\(\rho>0\)**, even if any number of own right cuts intervene. This extends the within-interval result of 696-60.

The one-interval width identity is

\[
\deg J_{i+1}+r_i-\deg J_i
= B_i+1-\sum_j s_{ij}
= A_i+\sum_j\rho_{ij}-A_{i+1}.
\]

The first equality counts all extensions of the left edge and all deletions of its highest monomial. The second counts the change of distance to the predecessor, whose only right-tip displacements in the interval are the \(\rho_{ij}\). The absolute erased degrees and the available right-anchored prefix therefore have different monotonicity. If the first erased degree is \(D\) and the cumulative right retreat is \(R\), the inherited prefix available from that initial frame has length \(\max(0,D-R)\). This width can be exhausted by right cuts. Its availability also does not imply a mismatch against the new template, even in the absence of every left edit.

## A single pullback for any finite chain

Let

\[
R_t=\sum_{i<t}r_i,\qquad T_t=\sum_{i<t}(B_i+1).
\]

Multiply the update of 696-63 by \(X^{r_i}\) and use \(U^{B_i+1}f_{B_i}=1\). This gives each of the induction steps

\[
X^{r_i}J_{i+1}=U^{B_i+1}J_i+1+
\sum_j X^{d_{ij}}U^{B_i+1-a_{ij}}.
\]

Transport to the original frame with \(X^{R_i}\), then multiply by the later passage factors. Induction yields the exact finite polynomial identity

\[
X^{R_t}J_t =
U^{T_t}J_0+
\sum_{i<t}X^{R_i}U^{T_t-T_{i+1}}+
\sum_{i<t,j}X^{R_i+d_{ij}}U^{T_t-T_i-a_{ij}} .
\]

The two sums record the constants introduced by right cuts and the monomials erased by left clips. For a putative packed contact in epoch \(t\), 696-61 requires agreement between \(J_t\) and \(f_{B_t}\) below \(\deg J_t\). Let \(D=\min_{i<t,j}(R_i+d_{ij})\), or \(+\infty\) if there were no such clips. Below \(L=\min(D,R_t+\deg J_t)\) the left terms have zero coefficients. Dividing by the power-series unit \(U^{T_t}\), with \(U^{-T_t}f_{B_t}=f_{T_t+B_t}\) and \(U^{-T_{i+1}}=f_{T_{i+1}-1}\), gives the necessary congruence

\[
J_0 \equiv X^{R_t} f_{T_t+B_t}
 +\sum_{i<t} X^{R_i}f_{T_{i+1}-1} \pmod {X^L}.
\]

For a history that actually has the displayed retreat and age values, the same steps are reversible below \(L\). This is an equivalence on that retained comparison domain. When \(L<R_t+\deg J_t\), it leaves part of the current root undecided. It is a test of the cumulative history in one congruence. The right clock \(B_t\) still reads the live successor word.

## Which ordinary neighbor changes require a new root

Apply the [raw oriented trip law](../696-campaign-2026-11-28T0015/ORIENTATION.md) before the first loss of orientation in the checked exterior. Under that law fully passed blocks retain their rightmost holes except for a possible leading-edge deletion. At a bulk fold the left block survives, and the right block can vanish only if it was a singleton. Its disappearance would immediately create a type-two gap and is the event being screened. Hence an orientation-preserving ordinary exterior trip can lose blocks only at the leading end. Loss of the predecessor of a surviving block makes that block first. Confined trips cannot insert a new predecessor, and the recurrent source exports at the right. In this regime the tracked block's successor cannot silently be replaced before the first failure. The new first block uses the leading-edge rules. A source or interface edit needs its own certified transition and restarts the bulk argument unless it satisfies the same equations.

For any interface update that merely replaces right clock \(B\) by \(C\ne B\) while preserving the inspected word and its coordinate, the first coefficient on which \(f_B\) and \(f_C\) differ is \(G=\operatorname{lowbit}(|B-C|)\). Their difference is a power-series unit times \(1+U^{|B-C|}\), whose first nonzero term is \(X^G\). This follows by writing the exponent as \(Gm\) for odd \(m\) and using \(U^G=1+X^G\). If the old first mismatch has index \(j\) and both positions are within the protected domain, the new first mismatch is \(\min(j,G)\) when \(j\ne G\). At \(j=G\) it cancels, and the first coefficient above \(G\) must be read. For example, the odd word \(1+X^4+X^8\) has mismatch index 1 at clock 2 and agrees throughout at clock 3. This is a clock-only example. No raw neighbor-change history is assigned to it. Lean checks the first-differing-bit form and the propagation or cancellation of the old mismatch. [Template retiming](TemplateRetime.lean)

## Right cut alone can erase the mismatch

There is an ordinary private input with both neighbor identities stable through three consecutive right cuts. Both intervals between them have **zero left clips**. Its first two roots, in their successive right frames, are

| Right-root check | Completed raw steps | Right tip | Word | Clock |
|---|---:|---:|---|---:|
| First | 397 | 0 | \(1+X^{12}+X^{16}\) | 3 |
| Second | 4,837 | −12 | \(1+X^8+X^{16}\) | 7 |

The first differs from \(f_3\) at coefficient 4 before its top. As predicted, the next cut retreats four lanes. Algebraically \(U^4J_0+1=X^4(1+X^8+X^{16})\). The new clock is \(4+3=7\). The second word agrees with \(f_7\) through its top coefficient, and seven full passes produce \(S_{24}=1+X+\cdots+X^{23}\).

At raw step 27,303 the next right contact has preceding physical gap four, between holes at −85 and −81. The packed block ends at −12 and the first turning pair is −12,−11. By step 27,589 that cut leaves only the tracked hole at −84, adjacent to the old predecessor at −85. By step 27,686 its next consumption has produced a type-two gap from −130 to −8. The instance refutes induction over all ordinary oriented inputs using existence of a protected discrepancy, even if left clips and neighbor changes are disallowed. Only the stated finite prefix of this private input is used. Its reachability from blank is unproved. [Private raw and trip comparison](private_reset.py) · [Lean raw checkpoints](ResetWitness.lean)

The clocks \(3\) and \(7\) and span \(24\) are minimal in the following precise class: a genuine positive-clock root with a protected mismatch, then one genuine right reset, followed by unedited packing at gap four. The second clock \(C\) has \(C+1\) dyadic by 696-62. With bridge retreat \(r\), \(r<C\), so the odd-grid valuation test below gives \(B+1=\operatorname{lowbit}(r)\). Since \(B\ge2\), it follows that \(B\ge3\), \(r\ge4\), and then \(C\ge7\). For this smallest clock pair \(r=4\). Packed span 8 would give the second root \(1\) and consequently the first root \(U^{-4}(1+X^4)=1\), leaving no protected mismatch. The next odd multiple of eight is 24, as realized above.

## The preceding epoch imposes a second binary filter

Write \(W\) for the word before the bridge right cut, \(r\) for that cut's retreat, \(J\) for its output root, \(C\) for the new clock, and \(V=\nu_U(W)\). Since \(UW=1+X^rJ\), the upcoming packing hypothesis has to be consistent with the independently known valuation \(V+1\) on the old side of the bridge. If the preceding stable epoch had no left clip, \(V=B\). If its last left clip was at positive age \(a\), \(V=B-a\), because the post-clip word is odd. If its only left clip was immediate, \(V\ge B+1\). The valuation can also be read by exact division of the old polynomial.

### No left clip or first left clip at positive age in the new epoch

If packing is possible, \(J\) is odd and supported on a dyadic grid of step \(G=\operatorname{lowbit}(C+1)\). In the no-clip branch \(G=C+1\), by the packed span factorization. In the positive-age branch this is the first age of the increasing dyadic itinerary. Descent through the first clip gives a grid-aligned pre-clip word and division by \(1+X^G\) preserves the grid. Put \(R=\operatorname{lowbit}(r)\). Substituting \(Y=U\) makes \(J\) a polynomial in \(Y^G\) with constant 1. The least nonconstant degree of \(X^r=(1+Y)^r\) is \(R\). Therefore

\[
R<G\ \Longrightarrow\ V+1=R,\qquad
R\ge G\ \Longrightarrow\ G\mid V+1.
\]

The no-clip branch always has \(R<G\), since the new successor spacing is positive and \(r<C\).

### Immediate first left clip in the new epoch

Let \(n\) be its proposed packed span and \(d=n-\sum_j\rho_j\) the exponent removed at age zero, as in 696-63. Put \(J=X^d+H\). Let \(K=\operatorname{lowbit}(n)\) and \(v=K-(C+1)\) when there is only this clip. For at least two clips let \(K=\operatorname{lowbit}(\rho_2)\) and \(v=K-(\rho_1+s_1)\). Then \(H=U^v H_*\) for an odd word \(H_*\) supported on the \(K\)-grid, with \(0<v<K\). For one clip this follows directly by dividing \(S_n\) by \(U^C\). For two or more, use the descending grid at the second pre-clip word and divide it first by \(U^K=1+X^K\), then multiply by \(U^v\).

With \(g=\operatorname{lowbit}(r+d)\) and \(R=\operatorname{lowbit}(r)\), the exact test is on

\[
UW=1+X^{r+d}+X^r U^vH_*.
\]

- If \(g\ne v\), the two summands after grouping \(1+X^{r+d}\) have unequal first degrees in \(Y=U\), giving \(V+1=\min(g,v)\).
- If \(g=v\) and \(R<g\), the degree-\(g\) terms cancel. The next degree below \(2g\) is exactly \(g+R\), from \(X^r\). Thus \(V+1=g+R\).
- If \(g=v\) and \(R\ge g\), both polynomials lie on the \(g\)-grid in \(Y\). The first degree cancels, so \(V+1\) is a strictly larger multiple of \(g\). The whole polynomial is nonzero, since its constant term in \(X\) is 1.

These conditions generalize the specific earlier composed-valuation checks in [the orientation note](../696-campaign-2026-11-28T0015/ORIENTATION.md#composing-two-resets-rejects-the-six-observed-candidates-by-valuation-alone). All five branches occur in the bounded full bridge join. The cases and the finer coefficient test below were compared against exact polynomial division on 237,057 constructed comparisons. [Reproducer](bridge_check.py)

### Exact coefficient test for the preceding valuation

When the simple grid test does not fix the valuation, compute a prefix in the *evaluation* coordinate \(Y=U=1+X\). The hypothetical packing determines \(Y^C J\) in this coordinate. From the full forward identity of 696-63 and then the bridge identity,

\[
F(Y):=Y^{C+1}W(1+Y)=Y^C+(1+Y)^r S_n(1+Y)+
\sum_j Y^{C-a_j}(1+Y)^{r+d_j},
\qquad d_j=n-\sum_{\ell\ge j}\rho_\ell.
\]

This is independent of a guess about the old word. For \(L(m,k)=[\,k\ge0,\ k\mathbin{\&}m=k\,]\), the binomial coefficient of degree \(k\) in \((1+Y)^m\) equals \(L(m,k)\) over \(\mathbb F_2\). This follows by expanding one factor \(1+Y^{2^b}\) for each set bit of \(m\). Also \(Y S_n(1+Y)=1+(1+Y)^n\). Hence the exact coefficient is

\[
[Y^k]F=[k=C]+L(r+n,k+1)+L(r,k+1)+\sum_j L(r+d_j,k-C+a_j).
\]

For exact old valuation \(V\), the first nonzero coefficient has to be at \(C+V+1\). For a guaranteed lower bound \(V\ge V_0\), all coefficients below \(C+V_0+1\) must vanish. A failure excludes the hypothesized packing from the given clock and cut history. The check does not require materializing either full word. A test through coefficient \(h\) depends on the exponents only modulo a dyadic modulus strictly larger than \(h+1\), since only those lower bits enter \(L\). This supplies a finite residue test for bounded checking depths.

## Residual

Before this segment, an ordinary interval passing 696-62 still required exclusion of a root matching its template through the protected prefix. After this segment, in an ordinary tag-preserving chain it suffices to exclude such matches **among histories that also pass the bridge valuation**, or to falsify their cumulative pullback congruence over its usable depth. At the first ordinary exterior failure there is no additional arbitrary bulk successor swap to guess. Anchor, source-interface, and leading-edge cases still use their separate arguments.

The gap-four-only archive enables 5,189 exact links, of which the simple test rejects 4,217. To join every event, replay the exact same \(2^{21}\)-trip exposure with preceding right cuts also logged when their left gap was larger. The original turn stream and candidate table match the archived SHA-256 digests. All 12,792 prior clock survivors link to an earlier cut. The simple cases reject 6,357. The exact coefficient test above rejects a further 3,917, for **10,274 exclusions**. Of the remainder, 2,326 satisfy the exact valuation and 192 have only an old valuation lower bound. The largest remaining family is the positive first left age, with 1,105 cases including its ten lower-bound-only records. All 2,518 are still excluded in this measured prefix by the already recorded root mismatch of 696-64. These are finite observations within the same exposure. [Rerun and transcript](VERIFICATION.md)

The private \(3\to7\) example passes the new bridge test, since \(V+1=4\) and \(R=4<G=8\). Thus a proof still needs a restriction on **reachable adjacent roots and wall spacings** that excludes compatible bridge/template pairs, including this exact mechanism. The cumulative formula depends on actual right successor spacings and actual left retreats. It gives no autonomous integer hitting orbit. The next proposed experiment is to test a joint reachable constraint on the two neighboring reset outputs in the positive-first-age branch, with the unedited \(3\to7\) example as a falsification check. The criterion is validity across all allowed contacts of the proposed family.
