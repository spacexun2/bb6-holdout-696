# BB(6) holdout #55875

The blank-tape question reduces exactly to whether an integer iteration starting at **10** reaches a power of two. The reduction covers every legal input, including every even 2-adic valuation. An independent obstruction rules out fixed-modulus safety invariants and standard FAR and additive WFAR certificates for this machine. The orbit's power-of-two reachability remains open. The proofs here are mathematical derivations with bounded executable checks.

## Machine and conventions

Shawn's original 181,851-machine database uses the zero-based index **55875** (physical record **55,876**). The frozen 2026-10-30 list of 608 holdouts places the same table on one-based line **208**. The SHA-256 values of the original database gzip and frozen text are, respectively, `81c43b57e7fe618b5b42a961d0b02837caebb73fd80df7e68089c78c9d81aa1f` and `a5229ff6abd03dd30c59784c0d4e1465754991d197878c139951860ddcab556a`. [Shawn database release](https://discuss.bbchallenge.org/t/shawns-bb-6-holdouts/136) · [Frozen 608 list](https://wiki.bbchallenge.org/w/images/5/5e/BB6_holdouts_608.txt) · [Holdouts revision 11716](https://wiki.bbchallenge.org/w/index.php?oldid=11716)

`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`

| State | Read 0 | Read 1 |
| --- | --- | --- |
| A | 1RB | 0RF |
| B | 0LC | 1RE |
| C | --- | 1LD |
| D | 1LE | 0LB |
| E | 0RF | 0LD |
| F | 1RD | 1RA |

The start is state A on a two-sided all-zero tape. A triple is write, move, next state. The only undefined transition is C reading 0. Counts are numbers of **executed defined transitions**. An endpoint at C0 is counted at arrival, with no additional transition. Configurations below are expressed relative to the head.

The BusyCoq representative in the original orientation is `1RB0LB_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`. It differs at A1 alone, with `0LB` in place of `0RF`. The two strings in BusyCoq's TM494 are the respective left/right reflections of the representative and original. Reflection preserves the blank start and conjugates every transition. TM494's Rocq lemma gives the equivalence of their **blank-tape halting predicates**. The inspected TM494 statement and tables agree at BusyCoq's BB6 branch head `ce0118f4d51b8b1ab21491dc8d4c8fc8247f43c2` and the triage pin. Counts between the two tables can differ. In the direct block model, A1 on `1b` and its continuation have the same normalized effect in two original-table steps and four representative-table steps. The bounded checker reaches the same checkpoint after 100 and 106 defined transitions, respectively. [Current BB6 source](https://github.com/ccz181078/busycoq/blob/ce0118f4d51b8b1ab21491dc8d4c8fc8247f43c2/verify/Eqv_v3.v) · [TM494 at the triage pin](https://github.com/ccz181078/busycoq/blob/e0f9d4ab46f61e31e5b07181a92a9d1dca460f96/verify/Eqv_v3.v#L9475-L9489)

## Exact first-return theorem

Let $P(n)=0^\infty 1[A](01)^n0^\infty$, with the head on the first bit to the right of the state marker. The blank run reaches $P(2)$ at step 15 and $P(6)$ at step 100. Put $x=n+4$, $x\ge10$, and let $F(x)$ be the new value of $n+4$ at the next visit to any $P$, when there is such a visit. Write $\nu_p$ for the exponent of the prime $p$ in a positive integer.

| Input | Result |
| --- | --- |
| $x$ odd | $F(x)=(3x+1)/2$ |
| $x=2u,\ u$ odd | $F(x)=3u$ |
| $x=4u,\ u$ odd | $F(x)=6u+3$ |
| $x=2^v,\ v\ge3$ | Arrive at C0 after $4^v+2^v+v-17$ defined transitions from $P(2^v-4)$ |
| $x=2^vu,\ v\ge3$ odd, $u\ge3$ odd | $F(x)=((7\cdot2^{v-1}+2)/3)u+1$ |
| $x=2^vu,\ v\ge4$ even, $u\ge3$ odd | Use the terminating recurrence below |

For the last row initialize $M=x/2,\ \delta=1$. At each iteration let $e=\nu_2(M)$, $w=M/2^e$, and, for odd $e$, $h=(e-1)/2$.

| Guard | Output or update |
| --- | --- |
| $e=1$ | Return $3M+3(\delta+1)/2$ |
| $e$ even | Return $(7M+2w)/3+\delta$ |
| $e\ge3$ odd, $h$ even | Return $3M+(3h+3\delta+3)/2$ |
| $e\ge3$ odd, $h$ odd | Set $k=M+(h+\delta+2)/2$. Return $3k$ if $k$ is odd. Otherwise set $M\gets k+2,\ \delta\gets-3$ and iterate. |

Each restart adds $d=(e+2\delta+11)/4$, with $0<d<2^e$. Hence the new $e$ is $\nu_2(d)<e$, and the new odd part remains at least 3. Every safe return increases $x$, so all subsequent checkpoints stay in the stated domain. The finite tape moves for each return, and the terminal branch at precisely the powers of two, prove both directions of the reduction. If the integer orbit never reaches a terminal value, the positive-length returns supply arbitrarily many defined machine transitions. [Tape derivation](proofs/returns.md)

For Bell exponents this means $v\ge3$ and **$x=2^v$, $n=2^v-4$**. In Explorer's adjacent checkpoint convention the length is $e_{\rm E}=2^v-6$. The cost above starts at our A checkpoint and applies to the original table. For $v=3,4,5,6,7,8$ the executed-transition counts are $58,259,1044,4149,16502,65783$.

## Closure obstruction

**Theorem.** For every integer $m>0$, no subset $S\subseteq\{x\ge10\}$ whose membership is determined by $x\bmod m$ above some threshold can simultaneously contain 10, exclude all powers $2^v$ in its domain, and contain $F(x)$ whenever $x\in S$ has a defined return. This includes finite Boolean combinations of fixed moduli. The proof strips the known binary digits, uses two available return words to translate through the remaining odd residues, then forces a residue containing arbitrarily large powers of two. [Proof and automata corollaries](proofs/certificates.md)

**Corollary.** Any one-step forward-closed tape language that contains the blank configuration and excludes C0 has a restriction to $P(n)$ that is neither regular nor ultimately periodic in the repetition count. This excludes standard FAR of any finite size and standard additive WFAR/MITM-WFAR with an interval or finite union of intervals for each terminal state pair. The proof also covers a fixed finite dimension of blind additive counters with a semilinear terminal test under the tape encoding specified in the proof. Binary-digit automata for the integer $x$, intermediate counter tests, and abstractions with different closure obligations lie outside this corollary. [BB(5) paper, ``4.2, 4.6–4.7](https://arxiv.org/html/2509.12337v2#S4.SS2) · [MITM-WFAR certificate definition](https://github.com/Iijil1/MITMWFAR/blob/6ccb83268f5ae62f9bbc5fbc38c24239a371ba40/README.md#full-certificate)

## Forward boundary and counterexamples

For an even safe input $x=2^vu$, write $F(x)=A_vu+B_v$ and $a=\nu_2(F(x)+1)$. Let $E(x)$ do this first return and then the following $a$ odd returns, so $E(x)+1=3^a(F(x)+1)/2^a$. Along the orbit starting at 10, the accumulated precision $P$, initially 0, increases by $a+\nu_3(A_v)$ each such round and obeys $(x+4)^2\le196\cdot3^P$. After the first round this precision reconstructs $x+1$ from its residue, given the actual branch labels. A separation theorem against the admissible $2^t+1$ residues is still missing. For every even $v\ge4096$ and odd $u\ge3$, at least $\lfloor\sqrt v/2\rfloor$ further single returns are available safely after the first return. Beyond the guaranteed window, equality of two valuations can make the next branch depend on the original odd part. [Forward proofs and finite evidence](proofs/forward.md)

- The constructed checkpoint $x=21$ goes to 32. The constructed even checkpoint $x=176$ goes to 512 in one full even-to-even round. These refute using growth, first-return survival, or even-round survival at $v=4$ as global safety criteria.
- Starting at $256u$, the first three even-to-even values are $576u+14,\ 1296u+32,\ 3645u+107$. For every $t\ge117$ with $t\equiv117\pmod{972}$, the odd integer $u=(2^t-107)/3645$ gives a constructed halt at the third value. This shows that the one-round exclusion for even $v\ge6$ cannot be iterated solely on the initial valuation.
- On the actual orbit, zero-based even checkpoint 16 is $2{,}234{,}811{,}488=2^5\cdot69{,}837{,}859$. Its $x+1$ shares both $\nu_3=1$ and the first nonzero ternary digit with $2^5+1$. Also $242\longmapsto818$ lowers $\nu_3(x+1)$ from 5 to 2.
- A constructed input shares the next four full rounds' $(v,a,\nu_3(x),\nu_3(x+1))$ with actual zero-based even checkpoint 27 and reaches $2^{108435}$ after 12 single returns. A second example matches the absolute length (242 bits), initial bits (`101`), and one-round profile of actual checkpoint 150, reaching $2^{245}$ after three full rounds. Exact reconstructible inputs and profiles appear in [forward witnesses](proofs/finite-profiles.md).

## Public comparison and novelty ledger

The Explorer sources below are pinned to repository head `53d72c3b6eeeeca445bb590c103d2a418b75a0ac` as observed on 2026-11-27. GitHub's path history lists `86d6c168e9ffee6c7de28c26d9191dc18a849b19` as the most recent commit touching this machine's directory. The earlier triage archive `1ec55c130d138408211fb63a0c12029e7a28770f` was also inspected. The comparison below concerns these sources and the linked BusyCoq module. It makes no priority claim over unexamined public or private work.

| Item | Public baseline | Contribution represented here |
| --- | --- | --- |
| Coordinate bridge and ordinary odd length | Explorer's $C(e_{\rm E})$ has state E and right half `0(01)^e`. Its `enter` reaches F reading 1 after $6e_{\rm E}+8$ transitions. The next F1 reaches our $P(e_{\rm E}+2)$, so $x=e_{\rm E}+6$. Explorer proves `odd_step` for every odd $e_{\rm E}$, equivalent in this coordinate to $x\mapsto(3x+1)/2$. [Explorer `enter`](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/Rules.lean) · [`odd_step`](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/Macro.lean) | The odd formula is prior art. Our tape derivation uses A checkpoints and proves firstness there. |
| Even length and subsequent recovery | `even_start` handles every $e_{\rm E}=2i+4$, hence every even input in our domain $x\ge10$, up to an intermediate marked E checkpoint with blank left half and alternating runs of lengths `i` and `i+4`. In our coordinates its input is $n=2i+6$, $x=2i+10$. The reported low-valuation experiments at $e_{\rm E}\equiv0\bmod4$ and $e_{\rm E}\equiv6\bmod8$ correspond to $v=1$ and $v=2$, respectively. `Rules.lean` also proves individual absorption rules. The machine README reports tested second-stage and stack rules, with the multi-counter pass and small cases left open. [Explorer `even_start`](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/lean/Even.lean) · [Explorer machine analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) | The shared halving structure and partial even-branch rules are prior art. The full recovery for high odd valuations of even lengths, and the terminating recovery for **all even $v$**, are candidate contributions relative to the inspected sources. The proof covers the $u=3$ boundary and all decreasing restarts. |
| Bell hit and exact cost | Explorer names the same power-of-two family in its coordinate and gives simulation evidence and a terminal stack pattern. [Explorer analysis and status](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA) | The family itself is prior art. The all-exponent defined-transition formula from $P$ and its role in the exhaustive iff were absent from the inspected sources. |
| BusyCoq TM494 | Blank-tape halting equivalence of the two reflected tables. [TM494](https://github.com/ccz181078/busycoq/blob/e0f9d4ab46f61e31e5b07181a92a9d1dca460f96/verify/Eqv_v3.v#L9475-L9489) | The equivalence is prior art. The normalized scalar analysis for both orientations and the blank boot timings are documented here. The module alone gives neither a decision nor a time-preserving simulation of arbitrary $P(n)$. |
| Fixed modulus, FAR/WFAR, and forward limits | Explorer reports bounded modular and tape-language attempts. Published FAR/WFAR definitions describe the certificate classes used here. [Explorer machine analysis](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/blob/53d72c3b6eeeeca445bb590c103d2a418b75a0ac/holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) · [BB(5) definitions](https://arxiv.org/html/2509.12337v2#S4.SS6) | No equivalent all-moduli theorem, standard-certificate obstruction, or quantitative forward theorem was located in the machine-specific sources examined. These are candidate contributions, with the scope given above. |

## Bounded reproduction

Run from this directory with Python 3.10+ and its standard library. The aggregate command checks both machine tables, Bell costs, all three recovery implementations, the fixed-modulus example, and the forward witnesses. Pass `--only NAME` to run one named check or `--list` to list the checks. Each subprocess has a 20-second timeout. The forward run is capped at 2,048 integer rounds, and the two forward witnesses are replayed from fixed inputs.

```sh
python -B checks/reproduce.py
```

| Direct command | Checked result |
| --- | --- |
| `python -B checks/synthesis/verify_scalar55875.py` | Both boot counts, 80 constructed runs and 265,058 defined transitions in total. |
| `python -B checks/synthesis/bell_55875.py` | Six Bell costs, protected-prefix checks, and 21 continuations with odd part greater than 1. |
| `python -B checks/synthesis/fold-odd/verify.py` | 119 grouped odd-valuation cases through $v=65$, and 91,145 literal transitions. |
| `python -B checks/synthesis/fold-even/recovery.py --raw` | 252 grouped cases through even $v=126$, 320 protected-prefix fixtures, five literal first returns and 244,881 literal transitions. |
| `python -B checks/synthesis/affine55875.py --last 128` | Independent symbolic calculation of first-return length and cost over odd $u\ge3$ for each tested valuation $2\le v\le128$. |
| `python -B checks/synthesis/no_periodic55875.py --power 1024 --samples 1000 --show 23040` | Coefficient valuations through 1,024, with 1,000 bounded coset checks. |
| `python -B checks/synthesis/modulus_witness.py --modulus 23040` | Forces a full class $17\bmod45$, which includes $2^{81}$. |
| `python -B checks/forward/valuation.py --rounds 2048` | 32,983 synthetic arithmetic checks and 2,048 orbit transitions. Endpoint length 3,298 bits and $P=5,426$. |
| `python -B checks/forward/shadow.py` | Nine high-valuation window fixtures, the small-window formulas and three $v=8$ Bell witnesses. |
| `python -B checks/forward/witnesses.py` | Exact check of the two fixed forward-profile collisions and the startup checkpoints. |

[Aggregate run transcript](evidence/reproduction.txt) · [Retained project provenance](evidence/provenance.md)

The runnable files are project-owned and need no external repository. The unbounded claims rest on the derivations. The published Explorer Lean statements and BusyCoq Rocq lemma are cited and were inspected at source level. This dossier does not provide a Lean or Rocq formalization of its own theorems.

