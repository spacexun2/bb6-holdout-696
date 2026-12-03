# The clean right schedule as an integer recursion

**Scope.** Begin after a surviving ordinary left trim. Until a
prospective aligned packed right cut, assume the clean same-neighbor
interface, positive retreats, and only whole shared repaints and
stutters between right visits. Put L=r+s, h equal to the first
right delay, and b=L−h−1. Write w for the root's lane width and
W=w+h for its first right-visit width. Use the exact omitted-hole
test proved below.
This development allows **all** left-root polynomials, including
ones that do not themselves belong to F.

**Theorem.** If the phase test holds, b≥0, and the first right visit
is reached, the clean word-and-clock model for a terminal packed
aligned cut is as follows.

* If b=0, the first input is already packed and has left clock one.
* If b>0, put c=lowbit(b) and d=W mod c. The only additional
  feasibility condition in the model is 1≤d≤c−2. In particular
  c≥4. Thereafter each nonterminal visit with current budget B and
  width U requests exactly the replacement

      c = lowbit(B),   d = U mod c,
      s_right = c−1−d,  U_next = U + c−d,  B_next = B−c.

  After the first step all the requested replacements are positive.
  The terminal width is the result of the last rounding operation.
  This is an exact test inside the model. On the raw orbit one still
  has to prove that each requested replacement is actually supplied
  and that no other type of edit interrupts the interface.

## Phase condition

Work over `F_2` and put `Y = 1+X`. Let `P` be the leading word at
the left root. At right visit `i`, before clipping, let `P_i`, `U_i`
and `ell_i` be the leading word, its width, and the remaining left
clock. Define `D_i = 1 + Y^ell_i P_i`. The first visit follows `h`
whole repaints, so `P_0 = Y^h P`, `U_0 = w+h`, `ell_0 = L-h`, and
`D_0 = 1 + Y^L P`.

If a nonterminal visit clips and then has `t_i-1` whole repaints
before the next right visit, the clean interface gives

    P_(i+1) = Y^(t_i-1) (Y P_i + X^U_i),
    ell_(i+1) = ell_i - t_i,
    D_(i+1) = D_i + X^U_i Y^(ell_i-1).

The positive replacement increases the width by its length plus one,
so `U_(i+1) > U_i`. In a history reaching the terminal visit all
clock exponents in these identities are nonnegative. At that visit
`j` the left clock is one and the word is packed, hence
`Y P_j = 1 + X^U_j` and `D_j = X^U_j`. Inducting backwards through
the displayed identity gives `ord_X D_i = U_i`: the correction has
lowest term at `U_i` and `D_(i+1)` starts strictly later. If the first
visit is terminal, the terminal identity itself gives the result.
Thus every such history requires

    ord_X(1 + Y^L P) = w + h.

Multiplying by the unit `Y^(-L)` preserves this order. Because the
root word has no coefficient at or above its width `w`, the first
disagreement is the first omitted hole of `Y^(-L)`, at `w+h`.

## Schedule proof

At the first right visit the input agrees with the template
Y^(-(B+1)) through exponent U−1, with a hole in that template at
the next exponent U. This follows by multiplying the phase test at
the root by Y^h. The phase proof above forces the same condition
at every visit in a successful clean history. The support of `Y^(-m)` for `m>0` consists of indices `i` with
`i & (m-1) = 0`: modulo `X^(2^k)`, take the exponent
`2^k-m` for `2^k >= m` and expand its binary factors
`1+X^(2^j)`. Thus `U & B=0`, and the word has last hole `U-1`
by the definition of width.
If B=0 the template is the all-ones series and the prefix is packed.

For B>0, the dyadic back-propagation theorem requires the next
reset clock to be c=lowbit(B), as strictly increasing dyadic clocks
sum to B. The leading-word output of a right trim is YC+X^U.
It equals the truncation of Y^(-B) below U: the two terms at degree
U cancel there because C is short by the one omitted template hole.
The support of Y^(-B) is the set of indices i with i & (B−1)=0.
All are multiples of c. If d>0, the last supported index below U
is U−d, since U & B=0 also implies (U−d) & (B−1)=0. If d=0,
the retreat to any supported index below U is at least c, and
positive replacement is impossible. For d>0 the retreat is d
and c=d+s_right+1 gives exactly the stated feasibility condition.

The next U is U−d+c because right-prefix clock transfer increases
width by s_right+1. There is no term of Y^(-B) strictly between
U−d and U−d+c, so the current output agrees with that series all
the way to the new width. Its c−1 whole repaints give the new
template Y^(-(B−c+1)) through the last coefficient. The leading
and trailing endpoints of the actual painted word are both one.
The bit c of U was zero, so rounding clears only lower bits and
sets bit c. Consequently U_next & (B−c)=0 and the new width marks
the next omitted hole. This is the inductive phase condition.
If B−c>0, the next clock c' is at least 2c, and U_next mod c'
lies in {c,2c,...,c'−c}. Since c≥4, it lies in [1,c'−2].
All later forced replacements are therefore positive. Iterating
clears one bit of the finite budget per reset and ends at B=0.
The nominal geometry supplies the full shared repaints used here;
its realization is the remaining right-neighbor question.

For the archived singleton at trip 6,649, first-visit width U=1
and b=6. Its phase agrees, but c=2 offers no residue in [1,0].

**Evidence.** Written proof, under the already independently
reviewed clean polynomial and dyadic clock identities. The new
integer recursion is checked against literal polynomial updates
in a separate finite test. Model examples carry no assertion of
blank reachability.
