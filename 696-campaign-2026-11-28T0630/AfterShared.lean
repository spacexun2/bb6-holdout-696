import HistoryClocks

namespace Holdout696.PairedClocks

/-- The next right wall is six full passages from a shared retreat of two
with successor spacing four. The last left reset starts at its retreat plus
spacing. All passages between that reset and the contact are full. -/
theorem leftClockAfterFullPasses (reset : WallSpan) (count : Nat) :
    ((List.replicate count HistoryEvent.full).foldl recordEvent reset).leftClock =
      reset.leftClock-count := by
  induction count generalizing reset with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, ih, recordEvent]
    omega

/-- When the last left cut is after at least one full pass and the post-cut
word is odd, a packed contact equates its number of later full passages to
the packed valuation, one less than a power of two. -/
theorem laterCutBuckets {age retreat spacing exponent : Nat}
    (agePositive : 0<age) (retreatPositive : 0<retreat) (spacingPositive : 0<spacing)
    (rightWall : age+(2^exponent-1)=6)
    (leftWall : retreat+spacing=(2^exponent-1)+1) :
    (age=3 ∧ retreat+spacing=4 ∧ exponent=2) ∨
    (age=5 ∧ retreat=1 ∧ spacing=1 ∧ exponent=1) := by
  have small : exponent<3 := by
    by_cases bound : exponent<3
    · exact bound
    · have h : 2^3≤2^exponent := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have possibilities : exponent=0 ∨ exponent=1 ∨ exponent=2 := by omega
  rcases possibilities with h | h | h
  · subst exponent
    simp at leftWall
    omega
  · subst exponent
    simp at rightWall leftWall
    right
    omega
  · subst exponent
    simp at rightWall leftWall
    left
    omega

/-- For an immediate last left cut the clipped word is even. The six full
passes therefore put the packed valuation at least at seven. -/
theorem immediateCutBucket {retreat spacing exponent : Nat}
    (rightWall : 7≤2^exponent-1) (leftWall : retreat+spacing=6+1) :
    retreat+spacing=7 ∧ 3≤exponent := by
  refine ⟨leftWall,?_⟩
  by_cases bound : 3≤exponent
  · exact bound
  · have h : 2^exponent≤2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

#print axioms leftClockAfterFullPasses
#print axioms laterCutBuckets
#print axioms immediateCutBucket

end Holdout696.PairedClocks
