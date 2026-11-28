# #696 — Arbitrarily deep dependence of a replacement marker

Two private initially oriented tapes can have the same full tracked pair, all three clocks, and arbitrarily many identical endpoint holes of the exterior neighbor. They also have the same exterior span, exact valuation at $1+X$, endpoint run lengths, first spacing and nine-bit cyclic signature. After two full passes, their first exterior marker replacements occur at different distances. One continuation then deletes an interior singleton and the other preserves it. The construction uses the ordinary #696 sweep. It extends the case in which the exterior words already disagree at the next available hole. [Earlier two-root obstruction](B/PAIR-RACE.md) · [Independent raw replay](marker_lookahead.py)

## Seeds

Let $P=2^h\ge8$. All coordinates below are physical except indices of the polynomial. Put $B=3P+27$, $v=B+3P+10$, $\beta=v+7$, $m=P+20$, and $p=P-5$. The old left blank is 0. Its first block is the singleton at 5. The two blocks whose first common wall is at $B,B+1$ have holes

$$
L_0=\{B\},\qquad R_0=\{B+1,v-3,v\}.
$$

For the exterior block to the right use an exponent $j$ for the cell $\beta+3j$, anchored at its **left** endpoint. The two choices are

$$
F_i=S_m(X^2)+X^{p+18i}+X^{D},\qquad
D=2m-2+2(P+9),\qquad i\in\{0,1\}.
$$

The last exponent $D$ gives the first far cut $K_0=\beta+3D$. Add consecutive pairs at $K_j,K_j+1$ for $0\le j\le P+2$, with $K_j=K_0+j(3(P+6)+1)$. All other cells from the marker to $K_{P+2}+1$ are ones. Beyond that finite tape the tail is blank. The highest exterior hole of $F_i$ is $K_0$. The odd exponents $p,p+18$ insert a hole into the same even-indexed lane pattern, away from both ends.

The exterior blocks have equal span and weight. At $X=1+Y$ their constant coefficients cancel and their linear coefficients both equal one, from the sole odd exponent. Thus both have exact $U$-valuation one. Their difference at exponents $p$ and $p+18$ vanishes modulo $X^9+1$. The first and last packed runs each have length one. In particular any fixed number of initial and final holes can be made identical by raising $P$. The immediate old leading spacing is two lane units in both words. All other considered finite data on the two internal blocks are exact and identical.

## Propagation and two outcomes

1. The first deep fold is the real common reset at $B$. It gives the pair words $1,U$ in their respective right frames and clocks $(P+6,P+3,2)$. Their words follow the stable three-wall recurrence. The next two full passages come from the turns $K_0,K_1$, so the first outer-right fold is at $v$, with its right block packed of span four and its immediate right marker at $\beta-6=v+1$.
2. Within the leading part of the exterior word, the two full passes give $U^2 F_i$. The term $X^{D}$ and its far replacement are too far right to change this leading part. Put $w_i=p+18i$. The resulting first coefficients are $1+X^{w_i}+X^{w_i+2}+X^{2m}$ because $U^2=1+X^2$. The fold at $v$ erases the leading exterior hole and exposes the next at distance $3w_i$. The right block retreats by twelve cells, to the singleton $x=v-12$. The middle clock is now $P$. The refreshed right clock is $4+w_i$, equal to $P-1$ or $P+17$.
3. On the early tape, the first right fold after replacement occurs after $P-1$ full passes from the singleton. Its word is $S_P$ and the middle gap is four. The cut at $x$ reduces it to the singleton at $x-3P=B-2$. The old exterior marker is then $x+1$. Its next hole is $x+4$: after deletion of its prior leading hole at $v+1$, the new leading polynomial starts with $1+X^2$ and, after $P-1$ full passes, $S_P(1+X^2)$ begins with $1+X$. Other terms are farther away. The next local fold is the middle at $B-3$ and it consumes the singleton at $B-2$.
4. On the late tape, $P$ full passes occur and the middle at $B-3$ wins before the right wall. The right word is $U^P=1+X^P$ so this fold deletes the left hole at $B-2$ and preserves the one at $x$. In both tapes the left word had $P+3$ full passes since the initial common reset. Its trailing run has length four because $U^{P+3}=(1+X^P)S_4$. After the final middle fold its rightmost hole is $B-15$. Hence the outgoing gap is $3P+17$ in the early tape, of type two, and $3P+13$ in the late tape, of type one.

For the sequence of far turns, each next unused pair has never been written by earlier shallower turns. The right cut at $K_j$ retreats its last hole to $K_j-3$. For $j=0$ the main portion of the exterior word is separated by more than $3P$ from that isolated right endpoint. For $j>0$, the immediately preceding far cut removed $K_{j-1}+1$, leaving $K_j$ as the sole hole of its block. The next hole after the erased $K_j+1$ is $K_{j+1}$ in its same residue. The restarted wall gap therefore has clock $P+7$, above the remaining number of far visits before the tested local outcome. No other new earlier adjacent pair is introduced. The initial block ending at 5 keeps its last hole, and its normalized fresh leading run stays ordinary by the left-marker lemma. These facts verify the two schedules through the stated middle folds. [Left-marker and ordinary rules](../696-campaign-2026-11-28T0015/LEFT-RESET.md)

The constructed roots share the entire local two-block state even after the two completed passes. Keeping an exact bounded list of exterior endpoint holes *at birth* does not determine the next marker. A proof using a symbolic state has to establish a property of the reachable exterior word that survives those Rule 102 passes and supplies the later spacing. The construction uses private finite tapes. It gives a limitation on abstraction and makes no blank-run reachability claim. Replay uses the original transition table and the independent complete-trip interpreter on four pairs for $P=8,16,32,64$, with 4,933,638 raw steps in total. [Replay](marker_lookahead.py)
