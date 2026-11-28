# Forward arithmetic and its boundary

Use $F$ and its safe input domain from the [dossier](../README.md). For a safe even input $x=2^v u$, $u$ odd, write $F(x)=A_vu+B_v$, $H_v=B_v+1$, $a=\nu_2(A_vu+H_v)$. If $y$ is odd then $F(y)+1=3(y+1)/2$. Thus after $F(x)$ exactly $a$ odd returns are needed to reach the next even value
$$
z=E(x)=3^a(A_vu+H_v)/2^a-1.
$$
The next even value can itself be terminal.

## Coefficient and one-round bounds

For positive even $v$, $0<B_v\le14v$, $\nu_2(B_v)<\nu_2(A_v)<v$, and $2^{\nu_2(A_v)}\ge4\cdot2^v/(v+12)$. To see the offset bound, sum the increments $d$ from the [return proof](returns.md). At internal $e\ge7$, $d\le2(e-\nu_2(d))$, using $d\le e$ and $\nu_2(d)\le d/2$. At $e=3$ use $d\le4(e-\nu_2(d))$. The resulting displacement is $b\le4(v-1-e)$, with $e$ now the exit exponent. Substitution in the four return formulas gives $0<B_v\le14v$. At an even exit $e$, $2^e\le(v+12)/4$ by the first restart, so the coefficient valuation $v-e$ gives the lower bound on its power of two. All other exits have coefficient valuation $v-1$. For $v\ge10$, $4\cdot2^v/(v+12)>14v$, and $v=2,4,6,8$ follow from the listed coefficients.

For those even $v$, the first return is greater than $2^v$ with valuation less than $v$, hence never a power. The other even input branches cannot reach a power directly either: $v=1$ and odd $v\ge3$ give odd values, and $v=2$ gives a multiple of three. Therefore the only one-return predecessors of terminal powers are $(4^j-1)/3,\ j\ge3$, which map to $2^{2j-1}$.

For even $v\ge6$, the **next even** value also cannot be a power. If $B_v$ is even, the first return is already even and safe. Otherwise put $a_0=\nu_2(B_v+1)$ and $s=\nu_2(A_v)$. At $v\ge30$ the coefficient bounds give $2^s>(14v+1)^3$, starting at $v=30$ and increasing faster than the right side. Thus $a=a_0<s$ and $0<D<2^{s-a}$, where $D=3^a(B_v+1)/2^a-1$. The next even value has valuation $\nu_2(D)<s-a<v$ while exceeding $2^v$. For even $6\le v\le28$ the two needed valuation inequalities are checked directly by the exact coefficients. At $v=4$, $E(x)=45u+17$ hits powers exactly at exponents $t\equiv9\bmod12,\ t\ge9$, by one period of $2\bmod45$.

## Growing ternary precision

Let $x_0=10$, $x_{i+1}=E(x_i)$ for every defined round. Put $P_0=0$ and $P_{i+1}=P_i+a_i+\nu_3(A_{v_i})$. With $R_i$ the least residue of $x_i+1\bmod3^{P_i}$, the update is
$$
R_{i+1}\equiv3^a2^{-(v+a)}\{A_v(R_i-1)+2^vH_v\}
      \pmod{3^{P_{i+1}}}.
$$
All inverse powers of 2 are taken modulo the indicated odd modulus. On the same $v,a$ branch, an input difference multiplies by $3^a A_v/2^{v+a}$, so the increment in 3-adic valuation of that difference is exactly $a+\nu_3(A_v)$. This increment is positive. The high odd and even division exits have $a\ge2$, since $F+1$ is twice an even integer. The other outputs have $A_v=3\cdot2^{v-1}$.

The retained sharper even-offset estimate is $H_v\le9(v+12)/8$ for even $v\ge4$. With a restart, the first displacement is $b_0=(v+12)/4$, with $L=\nu_2(b_0)$. Each further displacement is $d=(e_{\rm old}+5)/4\le e_{\rm old}-\nu_2(d)$. Thus $b\le b_0+L-e$ at the exit. For multiplication by 3, writing $F(x)=3(x/2+j)$ gives $j\le b_0+L-2$ after restart. For division by 3, $H_v\le(5/2)(b_0+L-e)-2$. Apply $L\le b_0/2$. Without a restart, the shifts $j=(v+2)/4$ or $j=(v+4)/4$ satisfy the same bound.

The pointwise inequality is
$$
(E(x)+4)^2\le 3^{a+\nu_3(A_v)}(x+4)^2 .
$$
Set $k=(3/2)^a$, so $E(x)+4=k(F(x)+1)+3$.

1. At a multiply-by-three exit with $a=0$, $v\ge6$, the offset bound gives $H_v\le x/6$, using $x\ge3\cdot2^v$. Hence $F+4\le(5/3)(x+4)$ and $25/9<3$.
2. At a multiply-by-three exit with $a\ge1$, $F+3\le2(x+4)$, using the same bound or the explicit $v=1,2$ constants. Then $E(x)+4\le k(F+3)\le2k(x+4)$. Squaring and dividing by $3^a$ leaves the factor $4(3/4)^a\le3$, covered by $\nu_3(A_v)=1$.
3. At the high odd and even division exits, $a\ge2$ and $F+1\le4x/3+4$. For high odd use $F+1\le5x/4+2$. For even division use $F+1=20u+8$ at $v=4$ and the slope bound $5/4$ plus $H_v\le x/12$ at $v\ge8$. Thus $E(x)+4\le(4/3)k(x+4)$, and $(16/9)(3/4)^a\le1$.

Induction gives $(x_i+4)^2\le196\cdot3^{P_i}$. The first round is $10\mapsto80$ with $a=4,\ P_1=5$. For $i\ge1$, put $N=3^{P_i}\ge243$. Then $0<x_i+1<x_i+4\le14\sqrt{N}<N$, so $R_i=x_i+1$. At a specified step a power target would have $2^t+4\le14\sqrt{N}$. In that range comparing residues is equivalent to comparing the integers themselves. The recurrence still depends on the actual $v,a$ and supplies no invariant separating all targets over the whole orbit.

## Finite safety window for high even valuations

Fix even $v\ge4096$ and odd $u\ge3$. Just after the first $F$, write $x_0=C_0u+D_0$, $C_0=A_v,D_0=B_v$. While $0<D_j<2^{w_j}$, $w_j=\nu_2(C_j)$, the valuation of $x_j$ is exactly $\nu_2(D_j)<w_j$ and $x_j>2^{w_j}$. So the state is safe and its next branch is determined by $D_j$. In an odd branch apply $C\gets3C/2,\ D\gets(3D+1)/2$. If $D_j$ is even with $e=\nu_2(D_j)$, apply $C\gets A_eC/2^e,\ D\gets A_eD/2^e+B_e$. These formulas are used on $D_j$ even if it is a power, because $x_j$ is larger and lies in the safe branch. Also $x_j\equiv D_j\bmod3^{\nu_3(C_j)}$. This precision never decreases and increases by one at each odd return.

With $L=\operatorname{bitlength}(14v)$, $D_0<2^L$, and $D_{j+1}\le8D_j$ by the coefficient bounds and the low branches. Binary precision loses at most $L+3j$ per step. Consequently a sufficient condition for safe $j=0,\ldots,K$ is
$$
(K+1)L+3K(K+1)/2\le\nu_2(A_v).
$$
For $v\ge4096$ one has $L\le\sqrt v/3$ by bounding on dyadic intervals, and $\nu_2(A_v)\ge3v/4$. The inequality holds with $K=\lfloor\sqrt v/2\rfloor$, yielding that many further single returns after the first. If instead $\nu_2(C)=\nu_2(D)=w$, write $C=2^w c,D=2^w d$ with $c,d$ odd. For each $k\ge1$, $cu+d\equiv2^k\bmod2^{k+1}$ gives infinitely many odd $u$ of next valuation $w+k$. Uniformity can genuinely fail beyond the window.

| Input $2^v u$ | First even value | Second | Third | Odd-run lengths |
| --- | --- | --- | --- | --- |
| $v=6$ | $96u+6$ | $216u+14$ | $486u+32$ | $0,1,1$ |
| $v=8$ | $576u+14$ | $1296u+32$ | $3645u+107$ | $1,1,2$ |
| $v=10$ | $2304u+14$ | $5184u+32$ | $13851u+89$ | $1,1,2$ |

These identities come from substitution with $u\ge3$ odd. For $v=8$, the first two later valuations are 1 and 4, and $2^t\bmod3645=107$ exactly when $t\equiv117\bmod972$. Thus $u=(2^t-107)/3645,\ t\ge117$, gives a third-round hit. In the first 2,048 actual even entries, $v=6,8,10$ occur 34, 5, 2 times, initially at indices 84, 1093, 1041, respectively. None of the five actual $v=8$ entries hits on the third round. The general window for $v\ge4096$ is a conditional result about constructed or actual inputs of that size. The observed valuations in the bounded prefix are at most 13.

[Exact profile counterexamples](finite-profiles.md) · [Reproduction transcript](../evidence/reproduction.txt)

