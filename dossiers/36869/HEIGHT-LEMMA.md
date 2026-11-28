# BB(6) #36869 — two-round prefix heights and a deterministic fuel bound

Machine `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`. Shawn index 36869, line 142 of the frozen 608 list. We use Explorer's published visit and token semantics as inputs, with independent arithmetic and raw-machine verification. The conclusions here are handwritten lemmas about those rules. In particular they do not yet decide blank-tape halting.

## 1. A closed alternating front until the first incomplete visit

The three clean tokens L, O, I encode `1010`, `000`, `100`. The defect tokens \(x,j,z\) encode `10`, `1`, `0`. Work on the mirrored scan order from the front toward the old tape. A round applies one A visit, which must leave a clean word C for this argument, then adds an \(x\) in front. Represent the resulting tape using \(xL=Lx\) and \(xI=Lz\) as bit-word identities. Only leading \(xL\)'s are commuted. Trailing O's can be trimmed as blank padding.

For \(m\ge2\), define two front types, with arbitrary clean remainder R:

\[
 X_m(R)=L^m\,x\,O\,L^{m-1}I\,R,\qquad
 Z_m(R)=L^m\,z\,L^{m-1}O\,R .
\]

The O at the end of the displayed prefix of \(Z_m\) can be a blank digit. At any successful clean round these front types map as follows:

\[
 X_m\longmapsto Z_{m+1},\qquad Z_m\longmapsto X_m .
\]

**From \(X_m\).** After the leading \(m\) doublers, the visit count at \(x\) is \(2^m\). Moving \(x\) through O spends one visit. The \(2^m-1\) remaining visits turn the emitted O into I and leave \(2^{m-1}-1\) visits on \(xL^{m-1}IR\). The second run of doublers passes
\(q=(2^{m-1}-1)2^{m-1}\) visits to \(xIR\). The first of these emits L O and starts the modified E visit on R. The L O pair passes the other \(q-1\) visits unchanged and retains its two tokens. The clean output begins \(L^m I L^m O\), which normalizes after prepending \(x\) to \(L^{m+1}zL^m O\).

**From \(Z_m\).** At \(z\) there are \(2^m\) visits. One makes \(j\), and the next makes a leading O plus the modified E visit on \(L^{m-1}OR\). That visit leaves \(L^{m-1}jR\). The leading O receives \(2^m-2\) follow-up visits, so it remains O and passes \(2^{m-1}-1\) visits through \(L^{m-1}\). The count at \(jR\) is again \(q=(2^{m-1}-1)2^{m-1}\), which is positive and even. A first visit at \(j\) emits O; the other \(q-1\) change that digit to I. At an implicit blank end the finite convention yields the same I followed by the remaining binary carry. Thus the clean output begins \(L^m O L^{m-1}I\), and prepending \(x\) gives \(X_m\). If the initial O after \(L^{m-1}\) was an implicit blank digit, the modified E visit at the end already gives I and the positive even carry preserves I.

On the genuine blank orbit the published round 9 anchor is at 5,848 executed transitions. The next checkpoint, step 13,964, is \(Z_5\). Both are independently recovered from the raw transition table. This gives the alternating front on the blank orbit **as long as the preceding visits finish cleanly**.

## 2. Prefix height estimates

Write \(h_w(p)\) for the number of L tokens minus the number of O or I tokens in the first \(p\) tokens of \(w\). Defects have weight zero. A and its batches preserve the L/digit type of every already clean token in an untouched suffix, apart from extending or trimming blank digits at the bottom. Ordinary carries in an emitted prefix can change the value of a digit (O versus I) and the visit count delivered further, with no change to its weight \(-1\).

Remove the \(m\) leading L's and write the remainder of the input as \(dU\), \(d=x\) or \(z\). Initially compare \(dU\) with \(xD\), where D is the clean material produced after the \(m\) leading L's. This comparison moves the new front \(x\) across the first \(m\) L's only. In the scan of U, let \(\ell\) be the output token count minus the consumed clean input token count, and let \(\Delta\) be the same difference in signed weight. Take \(\epsilon=0\) if \(d=x\), and \(\epsilon=-2\) if \(d=z\). With \(d=z\) the first two visits take \(z\) to \(j\) and then emit a digit before entering modified E. This gives \((1,-1)=(1,\epsilon+1)\).

The active mode \(E\) here is the modified E operation, \(j\) is a waiting one-bit defect, and Dgt means an emitted digit. The table tracks only token types, which suffice to compare heights at each cut.

| Mode and input | Output types | Next mode | Change in \((\ell,\Delta)\) |
|---|---|---|---|
| \(x\) reads L or O | same type | \(x\) | \(0,0\) |
| \(x\) reads I | L Dgt | \(E\) | \(+1,+1\) |
| \(E\) reads L | L | \(E\) | \(0,0\) |
| \(E\) reads O | empty | \(j\) | \(-1,+1\) |
| \(E\) reads IL | Dgt | \(x\) | \(-1,-1\) |
| \(E\) reads II | Dgt | \(j\) | \(-1,+1\) |
| \(j\) before a nonempty suffix | Dgt | \(E\) | \(+1,-1\) |
| \(E\) reads IO | L | finished | \(-1,+3\) |

For `IL`, the one A visit launched by the E rule is combined with the subsequent A visits to the pending \(x\); the count can change how far it travels, while the type emitted at this row is a digit. At any internal cut of the two-letter emission `L Dgt`, its first L replaces the consumed I of weight \(-1\), so the intermediate aligned height increases by 2 relative to entry. A terminal blank-end rule appends output only after the last common cut it can affect. In the case \(E\) sees a final explicit I and then an implicit blank, its existing lead is already one token, and the final L is past the last input cut. Other extensions of blank digits are also past the last common cut. Stopping before an active defect is removed is outside the clean-round hypothesis.

By inspection of every row, the running pair is \((0,\epsilon)\) in \(x\), \((1,\epsilon+1)\) in \(E\), \((0,\epsilon+2)\) in \(j\), and \((0,\epsilon+4)\) after internal death. Thus with lag zero the signed difference at an aligned cut is at least \(\epsilon\). With lag one, moving the input comparison one token forward subtracts at most 1, giving the same bound. Ordinary carries after internal death preserve it. This proves the lower bound \(\epsilon\) on common cuts *after the old marker* in the partially normalized comparison. At \(p\le m+1\), the first \(m\) L's are unchanged and both old and new markers have weight zero, so the increment is nonnegative.

To finish normalizing, each interchange \(xL\to Lx\) increases the height at the interior cut by 1 and leaves the other cuts unchanged. If an I is next, \(xI\to Lz\) increases the interior cut by 1 and **every cut after the new \(z\)** by 2. Thus:

- An \(x\)-round never lowers a common cut. If the new defect is \(z\), it gains at least 2 at every cut after that \(z\).
- A \(z\)-round can lower a common cut by at most 2, with no decrease up to and including the cut just after the old \(z\).

**Two-round lemma.** In either of the front phases in Section 1 with \(m\ge2\), suppose two successive visits each finish cleanly. For every cut shared by their three round words,

\[
h_{w_{k+2}}(p)\ge h_{w_k}(p).
\]

For \(X\to Z\to X\), combine the \(+2\) and \(-2\) bounds beyond the middle marker. Earlier cuts are nondecreasing in both steps. For \(Z\to X\to Z\), combine the bounds beyond the final marker. Before it the final word consists entirely of L's. At the cut just after the final marker its height is \(p-1\). The first word has a defect within this prefix, since the number of leading L's has only increased, so its height is at most \(p-1\). This conclusion covers the observed comparison before the first death whenever the cuts are retained in the intermediate and final rounds. The actual death index lies within the intermediate word under the token convention used by the check.

## 3. A deterministic weighted upper bound on required visits

Use the published suffix recurrences \(n_x,n_e,n_0\), which give sufficient counts for their respective modes. Set \(X(U)=n_x(U)-1\), \(E(U)=n_e(U)/2\). Group the tokens so that the modified E mode consumes the paired `IL`, `II` or `IO` together. Let \(s(B)\) be the signed height increment of a group B. Substitution into the integer recurrences gives the bounds below, with suffix contribution multiplied by \(2^{-s(B)}\).

| Current mode | Group B | Next mode | Additive cost \(c(B)\) |
|---|---|---|---:|
| \(X\) | L | \(X\) | 0 |
| \(X\) | O | \(X\) | 2 |
| \(X\) | I | \(E\) | 0 |
| \(E\) | L | \(E\) | \(1/4\) |
| \(E\) | O | \(E\) | \(1/2\) |
| \(E\) | IL | \(X\) | 0 |
| \(E\) | II | \(E\) | 1 |
| \(E\) | IO | terminate | 0 |

For example \(X(LU)=\lfloor X(U)/2\rfloor\), \(X(IU)=2E(U)\), \(E(ILU)=X(U)\), and \(E(IIU)=4E(U)+1\). The sole upper rounding allowance for an E on L is \(1/4\). Both modes have terminal value 0 on empty input, and E has value 0 on a lone final I. The grouping therefore terminates on every finite suffix.

For a defect preceded by \(m\) doublers, write \(p_i\) for the start cut of group i and \(B_i\) for that group. Induction on the groups gives

\[
\begin{aligned}
\frac{\operatorname{need}_x}{2^m}&\le 2^{-m}+\sum_i c(B_i)2^{-h(p_i)},\\
\frac{\operatorname{need}_z}{2^m}&\le 2^{1-m}+4\sum_i c(B_i)2^{-h(p_i)}.
\end{aligned}
\]

The second line uses \(\operatorname{need}_z=2n_e+2\), including the visit from \(z\) to \(j\). These are sufficient deterministic bounds without a digit distribution. If the visited portion has J groups and every group starts at height at least H, the sum is at most \(2J2^{-H}\). In particular, taking \(H\le m\), the sufficient condition \(2^H\ge 8J+2\) works for either starting defect. This is an upper bound on one round's fuel, conditional on a depth or height guarantee along the actual scan. It does not itself give that guarantee for new cuts.

## 4. Why the remaining floor obligation is substantive

For \(m\ge2\) write an exact odd-phase front with a controlled digit region:

\[
 L^m x O L^{m-1}I\ O^r I O R,
\]

with any clean R and \(r\ge m-1\). The last \(IO\) is a terminal pattern for \(E\). Its contribution to \(n_e\) is zero, so \(n_e(O^r IO R)=2^r-1\), independently of the digits after the terminal pattern. The demand at the initial \(x\) is then

\[
2\left\lceil 2^r/2^{m-1}\right\rceil+1=2^{r-m+2}+1.
\]

The two adjacent choices \(r=2m-3\) and \(r=2m-2\) are on opposite sides of the \(2^m\)-visit budget. This is also the exact crossing threshold for the displayed token representation: the modified E visit encountering each O produces \(j\), the next visit emits O, and the remaining visits cross that O at half rate. A terminal \(IO\) immediately removes the defect in modified E. Induction through the r O's gives the same count. An arbitrary length of prescribed periodic digits can follow the terminal pattern. Hence even the exact leading front plus the presence of a periodic tail does not by itself force access to the terminal pattern in time. These are constructed tapes. There is no claim that a threshold failure is reached from blank, or that one surviving defect by itself halts the machine.

The remaining induction must bound the signed cut cost as the visited zone advances. An equivalent sufficient direction is a protected periodic digit layer reached high enough before the visits run out, together with preservation of that layer when the defect disappears. If the number of digit-only words consumed in round \(k\) is \(\lambda_k\) and precisely four are appended, the arithmetic is \(|Z_{k+n}|=|Z_k|+4n-\sum_{i=k}^{k+n-1}\lambda_i\). Existing estimates that obtain a positive linear reservoir this way require a uniform bound on these cumulative losses along the true orbit. The two-round height lemma proves the retention of already compared heights. It does not restrict \(\lambda_i\), locate the next newly reached cut, or prohibit a death that erodes the exact layer. This is where the prior Antihydra-style condition or a genuinely new deterministic alternative remains necessary for this route.

## Evidence and scope

- [Explorer's token and visit proofs](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean/Tokens.lean)
- [Explorer's exact-recurrence definitions](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean/Need.lean)
- [Explorer's existing conditional nonhalting theorem](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean/Fuel.lean)
- [Last upstream dossier change checked, e185715](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/542)

Run the following independent scripts locally with Python 3.12+ and assertions enabled. The raw instruction limit is 150,000. The token simulation ends at round 128. Synthetic tests neither start from blank nor imply reachability.

~~~sh
python -B rounds.py --rounds 128 --length 8 --leading 13
python -B check_heights.py
python -B check_potential.py
~~~
