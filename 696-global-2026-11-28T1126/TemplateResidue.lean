import TemplateRetime

namespace Holdout696.Global

/-- If 2^k is the least dyadic width at least L, an L-coefficient template
    identifies exactly the bottom k bits of the clock. -/
theorem prefixClockResidue (b c L k : Nat) (hwidth : L ≤ 2^k)
    (minimal : ∀ j, j<k → 2^j < L) :
    below L (template b) (template c) ↔ b % 2^k = c % 2^k := by
  constructor
  · intro agreement
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases low : j<k
    · have bit := agreement (2^j) (minimal j low)
      rw [templateAtPower,templateAtPower] at bit
      have raw : b.testBit j = c.testBit j := by
        simpa using congrArg (fun x => !x) bit
      simp [Nat.testBit_mod_two_pow,low,raw]
    · simp [Nat.testBit_mod_two_pow,low]
  · intro clocks i inside
    have raw : (i &&& b) = (i &&& c) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.testBit_and]
      by_cases low : j<k
      · have bit := congrArg (fun x : Nat => x.testBit j) clocks
        have h : b.testBit j = c.testBit j := by
          simpa [Nat.testBit_mod_two_pow,low] using bit
        rw [h]
      · have power : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
        have small : i < 2^j := Nat.lt_of_lt_of_le inside (Nat.le_trans hwidth power)
        simp [Nat.testBit_lt_two_pow small]
    simp [template,raw]

#print axioms prefixClockResidue

end Holdout696.Global
