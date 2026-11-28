# Tape derivation of the first-return map

The machine and map are in the [dossier](../README.md). This proof uses the original table and coordinates relative to the head.

Write $(W,q,R)$ for $0^\infty W1[q]R$, with the first symbol of $R$ under the head. Let $X=10,\ Y=1110$ be left blocks and $Q=01,\ Z=10$ right pairs. Final zeros are implicit. The marked checkpoint is $H(k,T)=(\epsilon,A,Q^{k-1}100T)$, $k\ge1$. The pure checkpoint is $P(n)=(\epsilon,A,Q^n0^\infty)$.

## Protected block rules

Here $V,W$ are words of $X,Y$, $q_0=D,\ q_1=A$, and $T,R$ are eventually zero tails retained by the rules.

| Source | Target | Defined transitions |
| --- | --- | ---: |
| $(W,A,1bT)$ | $(WX,q_b,T)$ | 2 |
| $(W,D,1bT)$ | $(WX,q_b,T)$ | 4 |
| $(W,A,010bT)$ | $(WY,q_b,T)$ | 4 |
| $(VYX^k,D,0bT)$ | $(VX^{k+3},q_b,T)$ | $6k+16$ |
| $(X^k,D,0R)$ | $(\epsilon,A,Q^{k+1}R)$ | $2k+5$ |
| $(VYX^k,A,00T)$ | $(VX^{k+1},A,00ZT)$ | $6k+10$ |
| $(X^m,A,00T)$, $m\ge1$ | $(\epsilon,A,Q^{m-1}100ZT)$ | $2m+7$ |
| $(VYX^k,A,0110T)$ | $(VX^{k+1},A,000101T)$ | $6k+18$ |

The first three rows execute `A1 F_b`, `D1 B1 E0 F_b`, and `A0 B1 E0 F_b`. A D scan starting on 0 flips a pair with `D0 E1` and moves two cells left. With a Y present, it crosses $k+2$ pairs and then crosses the rewritten pairs and the final explicit pair with `D1 B1 E0 F_b`, using $b=0$ except for the final explicit pair. With all X it crosses $k+1$ pairs and reflects in `D0 E0 F1`. A-on-00 enters with `A0 B0 C1 D1 B0 C1`. A-on-0110 enters with `A0 B1 E1 D1 B1 E0 F0 D0 E1 D0 E1 D1 B0 C1`. The last C1 in each entry is protected by the final left block's 10. With a Y present, $k$ left pair flips, $k$ right pairs and `D1 B1 E0 F1` give the indicated suffix. With all X in the A-on-00 row, $m-1$ pair flips and `D0 E0 F1` give the edge result. With empty $W$ in the A-on-0110 case, the 11-instruction prefix followed by `D1 B0` reaches C0 after 13 instructions without reading the old right tail.

If $W$ contains $r$ Xs and $s$ Ys, $r+s>0$, A facing $00T$ replaces each Y with X and prepends Z to $T$. The edge rule then gives $H(r+s,Z^{s+1}T)$. With an infinite zero tail, D replaces each Y with three Xs and reflects to $P(1+r+3s)$.

## Low valuations and Bell cost

For odd $n=2k+1$, A sweeps $k$ copies of 0101 followed by 0100. D then sees $Y^{k+1}$ and zeros, yielding $P(3k+4)$. For even $n=2p>0$, A sweeps $p$ copies of 0101 and cleans the left to reach $H(p,Z^{p+1})$ after $3p^2+13p+7$ transitions. If $p=2j+1\ge3$, consume $j$ copies of 0101 and the marker's initial 10, yielding $(Y^jX,D,0Z^{p+1})$. The D rule gives $(Y^{j-1}X^4,A,Q^p0^\infty)$. The next sweep and D cleanup produce $P(6j+5)$. Thus these are the $x$ odd and $v=1$ rows. The finite boot takes 15 instructions to $P(2)$ and 85 more to $P(6)$.

For $q\ge1$, sweep $q$ copies of 0101 from $H(2q+2,T)$. Apply A on 0110, then $q-1$ Y cleanups and one edge cleanup. The result is
$$
H(2q+2,T)\longmapsto H(q,Z^q0Z^2T)
$$
in $3q^2+13q+15$ transitions, halving the parameter $k+2$. For $n=2^v-4,\ v\ge3$, the initial index $p=2^{v-1}-2$ takes $v-3$ folds to reach $H(2,T')$. This has right prefix 0110 and empty $W$, so it reaches C0 after 13 defined instructions. The initial cost is $3\cdot4^{v-1}+2^{v-1}-7$ and the fold costs are $3\cdot4^j+2^j+1$ for $j=v-2,\ldots,2$. Adding 13 yields $4^v+2^v+v-17$. Every intermediate empty-left A endpoint is marked and no pure return occurs in this branch.

## All even valuations and all remaining odd valuations

For $x=2^vu,\ v\ge2,\ u\ge3$ odd, start after the initial sweep at $H(M-2,Z^{M+\delta-2})$, $M=x/2,\delta=1$. The same form is used at restart with $\delta=-3$. Write $M=2^e w$, $w\ge3$ odd. After $e$ folds the index is $w-2$. The right tail has exponents $w-2,\ 2^j w\ (1\le j<e),\ M+\delta$, with a single zero separating successive Z runs.

For $k=2r+1\ge3$, opening $H(k,Z^a0R)$ sweeps $r$ copies of 0101 and uses A on 10, then D reflection. It reaches $(Y^{r-1}X^4,A,Q^{a-1}00R)$. When $a$ is even, the last 0100 produces D facing $R$ with $a/2$ extra Ys. When $a$ is odd, A ends on 00 with $(a-1)/2$ extra Ys. With $a=k$, A cleanup gives $H(k+2,Z^{k-1}R)$. At $k=1$, A on 10 and the D edge rule give the same identity in nine steps. This includes the boundary $w=3$.

Apply the identity at $k=w-2$. If $e=1$ it gives $H(w,Z^{3w+\delta-3})$. Otherwise the new exponents are $3w-3,\ 2^j w\ (2\le j<e),\ M+\delta$. Opening the first, even run gives D facing the remaining runs with $r_0=4,\ s_0=2w-3$ X and Y blocks, ending in Y. On a pair $Z^b0Z^c0T$, D sweeps the first $b$ pairs and converts the last Y to three Xs across the separator. A sweeps $Q^{c-1}00T$. The change is $b+3$ Xs and $\lfloor c/2\rfloor-1$ Ys. For even $c$, the exit is D on $T$ and ends in at least one Y on the left. For odd $c$, the exit is A on $00T$.

- **Even $e$.** There are $h=(e-2)/2$ interior pairs, with $\sum b=\sum c/2=B=(M-4w)/3$. D sweeps the final $M+\delta$ pairs, then cleans $r=4+B+3h+M+\delta$ and $s=2w-3+B-h$ to $P(1+r+3s)$. This gives $F(x)=(7M+2w)/3+\delta$. For odd original $v\ge3$, $e=v-1$ is even on entry, giving the stated high-odd formula immediately.
- **Odd $e\ge3$.** There are $h=(e-1)/2$ pairs, with $B=\sum b=(2M-4w)/3$ and $\sum\lfloor c/2\rfloor=B+(\delta-1)/2$. A cleanup begins with $r=4+B+3h,\ s=2w-3+B-h+(\delta-1)/2$. It produces $H(K,Z^L)$ where $K=r+s$ is odd, $L=s+1\equiv h\bmod2$, and $K+L=2M+h+\delta-2$.

For a single tail $H(K,Z^L)$, $K\ge3$ odd, the opening and D cleanup give $P(3(K+L-1)/2+2)$ when $L$ is even. When $L$ is odd, A cleanup returns $H(k,Z^{k-3})$ with $k=(K+L)/2+2$. If $k$ is odd, the even-tail formula returns $P(3k-4)$. If $k$ is even, restart with $M'=k+2,\delta'=-3$. The $e=1$ single tail above gives $k=M+(\delta+1)/2$, always odd. Substituting the odd-$e$ sum and parity gives the whole recurrence. At each restart $e\ge3$ and $M'-M=d=(e+2\delta+11)/4$ satisfies $0<d<2^e$. Thus $\nu_2(M')=\nu_2(d)<e$ and its odd part is still at least 3. This covers every even $v$, including $v=2$. For $v=2,4,6,8$, the coefficients of $F(2^v u)=A_vu+B_v$ are $(6,3),(20,7),(96,6),(384,9)$.

The only instruction that enters A is F1. In these paths A endpoints of right scans have nonempty left words. Marked edge returns $H$ interrupt the pure alternating pattern. The exceptional $H(1,Z0R)$ opening, when separated into its two rules, also breaks alternation after $Q^2$. The final D cleanup remains D until its edge reflection to $P$. These facts and the protected block rules exclude an earlier pure return or a C0 on every safe branch. The representative's replacement of the A-on-1 path has the same normalized output, via `A1 B1 E0 F_b` in four transitions.

Every safe output is larger than its input. This follows from the explicit formulas in the direct branches. For even $v\ge4$ use $M\ge x/2$ and the lower bounds $3M-3>x$ at a linear exit and $7M/3-3>x$ at a division exit ($x\ge48$). The machine can therefore be followed by the scalar map up to and including any terminal power.

[Bounded checks](../README.md#bounded-reproduction) · [Project provenance](../evidence/provenance.md)

