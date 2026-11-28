# #696 — The eleven old block lineages through rank zero

IDs 0 through 10 are fixed from left to right at the earlier anchor. That anchor is called trip 3966 in the Python census and follows 3,967 completed raw trips from blank. Its successful transition count is 8,803,587. Both conventions refer to the same head coordinate, −3967.

| ID | Anchor interval | First rank-zero interval | End of second settled period |
|---:|---|---|---|
| 0 | −3962 to −2489 | −1402976 to −932912 | −2815418 to −1873331 |
| 1 | −2485 to −2131 | −932905 to −747997 | −1873318 to −1501999 |
| 2 | −2115 to −1638 | −747990 to −598677 | −1501992 to −1201935 |
| 3 | −1637 to −1208 | −598673 to −478016 | −1201934 to −959987 |
| 4 | −1198 to −952 | −478009 to −384553 | −959986 to −769096 |
| 5 | −951 to −807 | −384552 to −306285 | −769095 to −614973 |
| 6 | −806 to −581 | −306275 to −245909 | −614966 to −492803 |
| 7 | −574 to −484 | −245908 to −195316 | −492790 to −393031 |
| 8 | −483 to −339 | −195297 to −156744 | −393018 to −315402 |
| 9 | −335 to −248 | −156740 to −125141 | −315368 to −251780 |
| 10 | −247 to −43 | −125137 to −99889 | −251770 to −201442 |

All eleven survive the finite replay. They are not eliminated by merely passing to the steady right source. The observer propagates two endpoints for each tag. A relevant turn is checked against the ordinary pass or clip cases. Changes of the leading fresh marker are treated separately. The observer aborts if a read of F comes close enough to affect a tracked word, an internal turn does not fit the cases, or a predicted endpoint is missing. At audited snapshots it scans every tagged word, checks the residue of every hole, maximality at both ends, and distinct left-to-right order. The observed endpoints and the numbers of intervening ordinary passes and cuts are in the recorded table. This is exact finite lineage evidence, with no claim that an old group survives forever. [Observer](lineage.inc) · [Endpoint records](lineages.tsv) · [Replay](replay-lineage.txt)

The immediate interactions are between consecutive blocks even when they have moved far from the right window. Continued ordinary scans transport the old labels without changing their order. A proof of left safety can specialize to an interaction involving a known old label or a block originating to its right, and must cover later substitutions even when the two labels already have distinct histories. [Earlier lineage geometry](../696-campaign-2026-11-28T0231/PAIRED-RESETS.md#old-lineages-and-blocks-emitted-by-the-right-edge)

## First shared fold of a newly exported pair

There is one more guarded step for the right-source stock. Take the exported left word and its right companion immediately after row 1025's outlet. Assume the left word is a bulk block, its exterior left wall stays in the same lineage, and outside-only trips before the first shared-wall return act as stutters for it. For example the latter condition holds when they turn strictly to the left of its exterior wall. Five canonical source moves after the outlet, from row 1026 through row 1031, pass the exported word completely. The two moves that right-clip the companion also count as full passes of this left word.

The exported left word has odd weight at birth. After the five full passes its exact $1+X$ valuation is five. A nonempty packed word has valuation $2^j-1$ for some $j$, which excludes five. Therefore this first shared right clip cannot collapse the left bulk word to one hole. The companion also survives the same fold because its gap after the first hole has length 12 and it has more holes inside the band. The reset keeps both lineages, and its new shared clock is $r_L+4$, where $r_L$ is the outgoing left word's trailing-hole count at that fold. The argument applies when the shared fold is actually reached before a competing left-side intervention. The exterior-left-first branch and all later overlaps with old lineages still need a reachability argument. [Source move table](../696-campaign-2026-11-28T0231/SourceOutlet.lean) · [Odd birth and shared clocks](../696-campaign-2026-11-28T0231/PAIRED-RESETS.md)
