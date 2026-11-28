import RootTemplate

namespace Holdout696.Global

theorem templateAtPower (b k : Nat) :
    template b (2^k) = !(b.testBit k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [template, beq_iff_eq, Bool.not_eq_true']
  constructor
  · intro z
    have bit := congrArg (fun w : Nat => w.testBit k) z
    simpa [Nat.testBit_two_pow] using bit
  · intro bit
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j=k
    · subst j
      simp [bit]
    · simp [Ne.symm h]

theorem templateRetime {b c k : Nat}
    (low : ∀ j, j<k → b.testBit j = c.testBit j)
    (different : b.testBit k ≠ c.testBit k) :
    below (2^k) (template b) (template c) ∧ template b (2^k) ≠ template c (2^k) := by
  refine ⟨?_,?_⟩
  · intro i hi
    have same : (i &&& b) = (i &&& c) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.testBit_and]
      by_cases h : j<k
      · rw [low j h]
      · have power : 2^k ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi power)]
    simp [template,same]
  · rw [templateAtPower,templateAtPower]
    intro eq
    exact different (by simpa using congrArg (fun x => !x) eq)

theorem discrepancyMovesOrCancels {a b c : Nat → Bool} {j g : Nat}
    (oldPrefix : below j a b) (oldDifference : a j ≠ b j)
    (changedPrefix : below g b c) (changed : b g ≠ c g) :
    below (min j g) a c ∧
      (j≠g → a (min j g) ≠ c (min j g)) ∧ (j=g → a j = c j) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact (oldPrefix i (Nat.lt_of_lt_of_le hi (Nat.min_le_left j g))).trans
      (changedPrefix i (Nat.lt_of_lt_of_le hi (Nat.min_le_right j g)))
  · intro hd
    rcases Nat.lt_or_gt_of_ne hd with jl | gl
    · rw [Nat.min_eq_left (Nat.le_of_lt jl), ← changedPrefix j jl]
      exact oldDifference
    · rw [Nat.min_eq_right (Nat.le_of_lt gl), oldPrefix g gl]
      exact changed
  · intro eq
    subst g
    cases hb : b j <;> cases ha : a j <;> cases hc : c j <;>
      simp_all

#print axioms templateRetime
#print axioms discrepancyMovesOrCancels

end Holdout696.Global
