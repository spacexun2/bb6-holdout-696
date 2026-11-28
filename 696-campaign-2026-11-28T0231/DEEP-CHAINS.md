# #696 — What a newly exposed type-2 seam can do

A hole is a physical zero. Block words have coefficients over $\mathbb F_2$ and are anchored at their **rightmost** hole, with exponent one representing three cells to the left. Write $U=1+X$ and $S_n=\sum_{j=0}^{n-1}X^j$. This analysis uses the raw first-F episode criterion and the ordinary sweep to describe a local defect from its creation to subsequent contact. [Raw Lean episode criterion](C/FirstFEpisode.lean) · [Explorer sweep and token rules](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/commit/51eea2e1bb7b763e17e8f470546b6b12f76cd447)

## First contact at a gap of two

Let $a,a+2=q$ be consecutive holes, and assume the scanner actually reaches B on the isolated one at $a+1$. The first F is at $q+1$. Each packed gap of three between successive holes in the $q$-block contributes a further three-instruction loop $F1,B1,D0$. After this packed initial run, the next hole at distance one causes F0, distance two causes a B0 turn, and distance at least four causes D1 followed by ordinary control. A gap internal to this block can only interrupt its run at distance at least six. Thus **the first F episode is fatal exactly when the whole $q$-block is packed and its following wall has length one.** After $k$ packed gaps, the three endings occur at $3k$, $3k+2$ and $3k+3$ successful transitions after first arrival in F. The Lean theorem covers implicit blanks and arbitrary tails.

The finite blank-run replay through 34,871,334 steps found 62 trips with a first F episode. Of the 14 whose initial F lay left of the last 106 cells, 11 resolved at a missing internal hole and three at the next wall. The longest first episode there had four F reads. These observations concern the first episode of each trip. [Raw census](cascade_replay.py)

## Clock for the direct route after singleton deletion

Suppose an ordinary turn at holes $Q,Q+1$ clips a surviving block on the left and deletes the entire middle block, a singleton at $Q+1$. Before the cut both inter-block gaps were type one. Write $r\ge1$ for the retreat of the predecessor in lane units, and write $q=Q+2+3s$ for the first hole of the next block, with $s\ge0$. The new left endpoint of the resulting seam is $a=Q-3r$. The new gap is exactly

$$
q-a=2+3(r+s).
$$

Its first possible gap-two contact requires $t=r+s$ complete passes under the stable marker hypotheses, since the right block moves its first hole left by three on each pass and the left endpoint at $a$ stays fixed. Each such pass multiplies the right block word by $U$ and moves its next wall mark left by three. Shallow trips that preserve the markers stutter. If the next block initially has word $H$, span $n_0$ and its right wall is at distance $1+3b$, this direct first episode can halt only if $b=t$ and

$$
U^tH=S_{n_0+t}.
$$

If $b<t$, the right cut preempts this direct episode. If $b>t$, its first contact is safe and either consumes a prefix of its block or ends it at the next wall. The claimed fatality under $b=t$ and equality assumes the next ordinary sweep actually reaches the gap-two B boundary without intervention.

There is a more exact source formula when the singleton was itself made by an earlier ordinary right clip of a packed block of length $m$. Suppose its preceding gap was four, the right neighbor survived as the same lane, and the relevant left marker stayed fixed between the two cuts. Let the old right neighbor, before that earlier right clip, have word $G$ of degree $d$ and first-to-second distance $3s$, with $s\ge1$. Its leftmost hole at the previous right cut was $b_M+1$ where $b_M$ was the old end of the packed block. If the predecessor's rightmost hole was $\alpha$, then $b_M=\alpha+4+3(m-1)$. The first cut deletes the old leftmost hole of $G$, leaves its next at $q=b_M+1+3s$, and writes the singleton at $\alpha+1$. The later cut at $\alpha$ consumes this singleton, leaves the predecessor's rightmost hole at $\alpha-3r$, and leaves $G+X^d$ unchanged. Hence

$$
t=m+r+s,\qquad H=G+X^d,\qquad n=d+m+r+1.
$$

For an even pre-cut $G$, $H(1)=1$, so a direct fatal template forces $P=2^{\nu_2(n)}=t+1$ and $G=X^d+S_{n/P}(X^P)$. Its pre-cut $U$-valuation is exactly $2^{\nu_2(m+r+1)}$, from the first nonconstant term of $X^d=(1+Y)^d$ modulo $Y^P$, since $d=n-(m+r+1)$ and $m+r+1<P$. The formulas only use the stated guard on the two cuts and later stable passes.

An initially oriented private tape supplies a complete witness at 989 successful steps, with fatal F at cell 9 after three full passes from the seam birth. Another seed shares the measured recurrent 130-cell right suffix, includes a four-hole packed middle block, and reaches F0 at cell 21 after 6,259 steps. Lean checks both witnesses. Independent exact raw replay on additional private seeds with the same right suffix realizes up to 256 F contacts after this two-cut mechanism. The unbounded formulas constrain the local clock; the concrete private witnesses do not establish its reachability from blank. [Lean witnesses](SyntheticCascade.lean) · [Raw replay](cascade_replay.py)

## A safe interior D1 gives an exact fixed-span map

Suppose a gap-two episode resolves inside its right block. Write $m\ge1$ for its initial number of packed holes and $k\ge m+1$ for the lane distance from the first hole to the first hole after that packed run. Let the word at contact be $G$, of degree $d$, with the left marker at $a$ and the entrance hole at $q=a+2$. The run erases the $m$ leading high exponents, leaving the residual word

$$
T=G+X^{d-m+1}S_m,\qquad \deg T=d-k.
$$

To see this from the atom law, the packed prefix gives $m$ consecutive token atoms followed by an ordinary run of length $3(k-m+1)-2\ge4$. These tokens all write ones on return because their next atoms are another token or an ordinary run longer than two. The ordinary atom ending at the first remaining hole at $q+3k$ writes its first hole at $q+3k-3$. The left predecessor keeps its rightmost hole, as the next atom there is a token. If the ordinary sweep fully passes the remainder and the next wall, the residual word becomes $UT$, the right wall moves left by three, and the new left gap is $2+3(k-1)$. After $k-1$ further complete passes that preserve the endpoints, the same block returns to gap two with its **original span** and word

$$
G_{\rm next}=U^kT.
$$

Shallow stutters may intervene. The fixed span follows from $\deg(U^kT)=d$. During the entire process the right clock pays exactly $k$. If the previous right clock is less than $k$, a right cut intervenes before this repeat. If equal, the repeat can halt only if the next word is packed, so $2^{\nu_2(d+1)}-1\ge k$. With stable right and left markers, any sequence of these completed repairs reduces the original right budget by at least two per repair. Lean proves the exact written prefix of the first repair for arbitrary token runs and arbitrary tails. The fixed-span and right-budget formulas use the additional stable-pass hypotheses. A kernel witness has F1 followed by D1 at step 153 and a later fatal F at step 1,241. Five independent raw replays check the formula and both walls before every repeated contact. [Raw rewrite](DeepRepairPrefix.lean) · [Lean witness](SyntheticCascade.lean) · [Fixed-span replay](repair_replay.py)

## A span with lowbit four cannot support two stable repairs before F0

Let $n=d+1$ be the common span and $P=2^{\nu_2(n)}$. Suppose a same-span safe interior repair $(m,k)$ is followed immediately at the next contact by $S_n$. The pre-repair word is forced to be

$$
G = X^{n-m}S_m + S_n/U^k,
\qquad 1\le m<k\le P-1.
$$

In particular $P\ge4$. If this word was itself produced by another completed repair with no intervening wall changes, then $\nu_U(G)\ge2$. Put $Y=U$ and reduce the two summands modulo $Y^2$. The packed-target quotient is $Y^{P-1-k}S_{n/P}(X^P)$. Its second factor is $1$ modulo $Y^2$, since $P\ge4$, $X^P=1+Y^P$, and $n/P$ is odd. For the prefix summand the constant coefficient is $m\bmod2$. Its coefficient of $Y$ is

$$
\sum_{i=n-m}^{n-1} i = m(n-m)+\binom m2 \equiv m+\binom m2\pmod 2.
$$

The four prefix residues at $m=0,1,2,3\bmod4$ are therefore $0,1+Y,Y,1$. Matching the quotient residues gives the necessary conditions for two consecutive repairs before the fatal contact.

| Last repair distance | Required packed run modulo four |
|---|---|
| $k\le P-3$ | $m\equiv0$ |
| $k=P-2$ | $m\equiv2$ |
| $k=P-1$ | $m\equiv3$ |

When the span is odd or twice odd, even one safe interior repair excludes a fatal stable repeat, since the packed word has valuation at most one. For $P=4$ only distances two and three can occur, and neither corresponding residue is possible for $1\le m<k$. Thus if the span is $4\bmod8$, a fatal contact cannot have two or more completed safe interior repairs immediately preceding it in the same stable sequence.

For $P\ge8$ the table forces the last repair to consume at least five ticks. In the first row $m$ is a positive multiple of four and $k>m$. The other two rows use $k\ge P-2\ge6$. Hence a stable sequence of $q\ge2$ repairs before F0 requires at least $2q+3$ ticks at the start. The fatal contact must occur exactly when all the ticks are spent, since its right wall gap is one. This gives an exclusion for any starting right clock below seven, without bounding the block's span.

The congruence is sharp as a test for $U^2$ divisibility. A span-eight private input permits two safe repairs $(1,2)$ and $(3,7)$ before F0. Its contact words are `0xb5`, `0xe1` and `0xff`. The raw kernel check observes the two safe F-to-A exits and F0 at step 8,233. Another Lean file checks the implication from the two-bit masks and the unbounded arithmetic bound on the clock. The polynomial truncation above is a written derivation. The arithmetic replay checks 42,192 exact ancestor words. Ordinary sweeps and stable endpoints between repairs are hypotheses throughout. [Exact replay](repair_replay.py) · [Clock arithmetic in Lean](RepairCongruence.lean) · [Concrete Lean witness](DoubleRepairWitness.lean) · [Kernel output](verification-source.txt)

## Remaining reachability condition

The first-episode argument offers a weaker target than forbidding all type-two gaps. For a first contact, prove a difference between the two wall clocks or a missing hole at the matching age. The fixed-span map handles one later class of successful episodes and identifies the competing right cut. Blank-run safety needs to constrain the actual source words and all reachable marker interventions. A condition that refers only to the existence of an earlier safe F episode admits the private witnesses above.
