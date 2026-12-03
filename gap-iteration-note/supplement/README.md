# Real-scaffold replant and parity tests

Run `python -B evidence/supplement/check.py evidence` from the extracted bundle.
The checker uses the authenticated late anchor and the flip coordinates in `cells.json`.

The replant preserves lane ends, ordering, gaps and hole-count parities.
It leaves all lanes from the third onwards unchanged at the start.
The five-lane filter forbids even, even and odd counts in the middle
three lanes when both outer gaps are one and the fifth lane is protected.
The finite replant avoids that signature through the packed cut.
Blank reachability of the constructed starting tape remains unproved.

For the parity test write lambda for the lowest set bit of U and e for
the mask of allowed inverse-series bits below lambda. The previous
supported exponent is U - lambda + e = w - 1. Thus eta + 1 = lambda - e.
Grouping smaller exponents by their first differing bit shows that the
root weight is odd exactly when e = 0. A complete repaint gives even
weight before the producing left trim, which removes one hole. An odd
root therefore forces eta + 1 = lambda = lowbit(L). In a legal first
nonterminal request, lowbit(d) = lambda and s_right + 1 = c - d has the
same low bit. In the terminal case L = eta + 1 by the zero budget.
The recount checks the truncated inverse series by its coefficient rule
and distinguishes terminal, illegal and legal first requests.
