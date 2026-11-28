# #696 — The measured transient and the obstruction to permanent confinement

## Conditional progress of the 96-cell certificate

For a projected path with $n$ non-stuttering moves from the measured seed, the certified rank is at most $\max(955-n,0)$. Each move at positive rank drops it strictly. The rank-zero set is closed, including all allowed fringe moves. Each ordinary active visit to the 121-cell inner window changes phase, so infinitely many such visits supply the required non-stuttering moves. A subsequent phase-18 growth then enters the deterministic 31-move source. These are implications for paths satisfying the tape-to-projection guard. The rank bounds the number of visible moves. [Kernel rank wrapper](Progress.lean) · [Certified table](../696-campaign-2026-11-28T0231/WideBand96.lean) · [Settled source](../696-campaign-2026-11-28T0231/STEADY-SOURCE.md)

## The actual blank-tape prefix reaches rank zero and the settled source

The word-parallel simulator starts from the raw machine table. It uses the earlier certificate to identify the suffix and its allowed transitions. A trip is counted only after its raw head has returned to A on the next blank cell to its left. The raw step number counts successful transitions.

| Checkpoint | Completed trips | Raw-equivalent steps | Table row |
|---|---:|---:|---:|
| Rank-955 seed | 4,059 | 9,224,817 | 0 |
| First rank zero | 1,402,979 | 1,034,458,255,009 | 1001 |
| First rank-zero phase-18 growth completed | 1,776,592 | 1,658,474,837,286 | 1034 |
| One full guarded source period completed | 2,239,654 | 2,633,406,718,624 | 1034 |
| Two full guarded source periods completed | 2,815,420 | 4,161,556,628,850 | 1034 |

At the first rank-zero checkpoint the head is at −1,402,979 and the right record is 265. There have been 898 non-stuttering moves and 433 active inner visits since the seed. By the guarded phase-18 growth the right record has grown to 269. The entire replay took about 44 seconds on the host. The imposed budget was 3,500,000 trips and 480 seconds for the instrumented run. Every token trip used literal instructions and checked F0. Ninety trips took this path from blank through the final checkpoint. The simulator additionally compared 595 selected trips against single-instruction execution, including their entire written tape, step counts and head and record. A separate self-check compares all 4,096 short tapes at nine word alignments. [Simulator](steady_trip.cpp) · [Instrumented run](replay-lineage.txt) · [Source period markers](schedule.tsv)

### Why the skip counts raw steps exactly

On a fresh A start, the first pair of consecutive holes marks the ordinary delimiter unless a gap of two holes forces a token first. This is the parsing property of the raw atom rules. The executable checks both patterns in parallel in the old tape, then chooses the first one in physical scanning order. For a token it switches to literal instructions. At an ordinary turn, the delimiter $q$ and the preceding hole at $q-1$ are filled. The stencil rewrites cells to their left. The virtual hole bits at $q,q+1$ are zero for this stencil, and the virtual bit at $q+2$ is one. The latter cancels the old hole at $q-1$. Farther right there is no write. If the first atom has exactly two ones, the fresh marker rewrite equals the XOR lookup at distance three. If it has more, the marker stays zero. A trip with no atoms is the three-step left blip.

Let $L$ be the physical distance from the old A head to $q$ and $k$ the number of ordinary atoms. The row contains $L-1$ cells in those atoms. The exact forward and return counts sum to $4L-1-6k$. Each ordinary atom has one old terminating zero, so a masked popcount gives $k$. Lean checks the arithmetic and marker law using the raw trip theorem. The C++ code runs these identities on packed 64-bit words. Its bit-level implementation and the trillion-step prefix are finite computational evidence. [Raw cost and marker law](JumpLaw.lean) · [Existing raw stencil](../696-campaign-2026-11-28T0231/OrdinaryStencil.lean)

## Any fixed right cut is reached again, or F0 occurs

The raw parser from a fresh A state either encounters an actual F0 or returns after finitely many steps. On a successful return the bit immediately right of the new fresh marker is zero or begins two consecutive ones. In the former case the forced three-step blip writes two ones, so the next fresh start begins with `011`. Combine a successful trip beginning with that prefix and its possible trailing blip into one normalized trip. Its first atom is always ordinary.

Fix a physical cut $K$. While the machine stays strictly to its left, choose an unchanged zero at a fixed coordinate $s\ge K$, appending implicit blank cells if needed. At each normalized start, list the zeros strictly after the fresh marker through $s$. Combine consecutive listed zeros of the same residue modulo three into one block. There are finitely many blocks, at least one because of $s$. An internal hole gap may be arbitrarily large.

### Output ownership, including safe F1

For each ordinary atom ending at an old hole $p$, its possible new holes are at $p$ and $p-3$, both in its own residue. The atom writes $p-3$ directly when its run has at least three ones. In the two-one case there is no such hole inside the atom. If the previous atom is ordinary, its terminator is the same coordinate and is filled. The fresh marker contribution is removed by normalization if present.

The only exceptional output of a maximal cluster of consecutive token atoms is a hole on the last cell of the cluster. All its old holes, which form a packed run in one residue, are filled. A cluster is preceded by an ordinary atom because the normalized input starts with two ones. The output has three cases.

1. If the following atom is a two-one ordinary atom ending at $p$, the exceptional hole is at $p-3$ and belongs to that following atom's old block.
2. If the following atom is a longer ordinary atom, even the exceptional cell is filled. Deleting the old token holes is the only action attributable to that cluster. The following atom may belong to the same old block.
3. If the cluster is terminal, write $d$ for the first B0 delimiter and $a$ for the old hole ending the preceding ordinary atom. With $m\ge1$ tokens the exceptional hole is at $d-1=a+3m$. It belongs to the same old block as $a$, which retains its hole at $a$ because it precedes a token. The deleted token cluster is a whole old block. Its first hole is two cells after $a$, its successive holes are three apart, and the delimiter is two cells after its last hole. The terminal cluster's residue differs from both neighbors, so this trip loses at least one old block.

These cases exhaust the raw paint. The output attributable to successive ordinary holes stays in order. Indeed two successive ordinary holes are at least three apart. Their output intervals meet at most in one endpoint, and the atom rule cancels the overlap. A nonterminal exceptional token cell precedes and contributes to the following ordinary hole. The terminal exceptional cell extends the preceding block past the deleted token block, with no intervening contribution. The delimiter is filled, and every cell to its right is unchanged. The only possible output hole between the new and old heads was the old fresh marker, which normalization fills. Each old block therefore contributes at most one ordered group in its own residue. Deletions and merges may decrease the number of blocks. Splitting or creating an additional block is impossible.

### A finite descending rank

For $m$ blocks define $m-1$ flags in physical left-to-right order. A flag is $1$ when its inter-block gap is larger than one. Interpret the rightmost flag as most significant, giving a binary number $v$. Define

$$
\mathcal R=2^m-1-v,\qquad 2^{m-1}\le\mathcal R\le2^m-1 .
$$

If the block count drops, the rank drops regardless of the new flags. Otherwise all old blocks survive separately. The final atom cannot be a terminal token by the third case. At the ordinary delimiter $d$, the adjacent old holes $d-1,d$ are in two different blocks. The left one's rightmost remaining hole is at most $d-4$, because the old endpoint is erased and its residue remains fixed. The right one's next hole is at least $d+3$. Their flag changes from $0$ to $1$. The right block keeps its rightmost hole and every farther-right block is unchanged. Therefore all flags to the right of this flag are unchanged. This increases $v$ strictly and drops $\mathcal R$, independently of the flags on the left. The argument includes earlier successful token clusters.

Consequently there are at most $2^m-2$ successful normalized trips strictly confined left of $K$, from the chosen snapshot with $m$ blocks through the frozen sentinel. Within $2^m-1$ normalized attempts the trajectory either visits $K$ or encounters F0. The kernel proof checks ordered ownership and strict loss at a terminal token in the exact painted list. It identifies the unchanged higher gap flags when the number of groups is preserved. The same proof constructs the exact normalization in the original raw execution and recurses on the decreasing rank. A separate finite check exercises all 262,144 normalized width-21 private inputs and compares each trip against raw instructions. [Rank](FrontierRank.lean) · [Raw group image](RawGroupCount.lean) · [Raw flag transition](RawFrontierMove.lean) · [Finite check](frontier_check.py)

The theorem `blankVisitsOrHalts` concerns the original implicit blank tape. For every integer cut, a finite raw prefix either reaches that coordinate or farther right, or encounters F0. It transfers the padded proof back to implicit blanks and checks that a new right record corresponds to a head visit. An infinite nonhalting blank run therefore has an unbounded right record. If visits to a fixed right cut cease and the head remains strictly to its left, the continuation must end at F0. The earlier one-bit lexicographic argument would give pointwise freezing for a hypothetical confined infinite sequence of returns. The block rank rules out that sequence. [Raw finite-progress theorem](NoBoundedRun.lean) · [Clean kernel rebuild](verification.txt)
