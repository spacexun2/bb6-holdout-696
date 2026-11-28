import Std

namespace F6

theorem twoWithWidth (u t w v : Nat) (slotSlack : u ≤ t)
    (fits : t+2 ≤ w) (before : v < 2^t) :
    v + 2*2^u < 2^w := by
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) slotSlack
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) fits
  rw [Nat.pow_succ 2 (t+1), Nat.pow_succ 2 t] at h₂
  omega

theorem atLeastOne (u t w v : Nat) (slotSlack : u ≤ t)
    (fits : t+1 ≤ w) (before : v < 2^t) :
    v + 2^u < 2^w := by
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) slotSlack
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) fits
  rw [Nat.pow_succ 2 t] at h₂
  omega

theorem twoWithSlot (u t w v : Nat) (slotSlack : u+1 ≤ t)
    (fits : t+1 ≤ w) (before : v < 2^t) :
    v + 2*2^u < 2^w := by
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) slotSlack
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) fits
  rw [Nat.pow_succ 2 u] at h₁
  rw [Nat.pow_succ 2 t] at h₂
  omega

theorem zeroForcesTooNarrow (u t w v : Nat) (slotSlack : u ≤ t)
    (before : v < 2^t) (zero : 2^w ≤ v + 2^u) : w ≤ t := by
  apply Nat.le_of_not_gt
  intro h
  have bound := atLeastOne u t w v slotSlack (by omega) before
  omega

theorem nestedDefectDistance (a w k : Int)
    (shortWidth : w ≤ a-1) (auxOrder : k ≤ w+1) :
    6 ≤ 3*(a-k+2) := by omega

theorem tightExactlyOne (u v : Nat) (before : v < 2^u) :
    v + 2^u < 2^(u+1) ∧ 2^(u+1) ≤ v + 2*2^u := by
  rw [Nat.pow_succ]
  omega

theorem chargeAfterHalving (b m : Nat) (eps : Bool) (hb : b ≤ 2*m) :
    (b + eps.toNat)/2 ≤ 2*m := by
  cases eps <;> simp_all <;> omega

theorem chargeAfterBridge (b m : Nat) (hb : b ≤ 2*m) :
    b + 2 ≤ 2*(m+1) := by omega

theorem twoFromBudget (width high : Nat) (enough : high+3 ≤ 2^width) :
    2 ≤ 2^width-1-high := by omega

theorem widthCharges (width high m : Nat) (low : high ≤ 2*m)
    (enough : 2*m+3 ≤ 2^width) :
    2 ≤ 2^width-1-high := by
  apply twoFromBudget
  omega

theorem shiftedFlag (p t i : Int) :
    p - 9 - 3*i = (p+3*t-2) - 3*(t+2+i) - 1 ∧
    p - 8 - 3*i = (p+3*t-2) - 3*(t+2+i) := by omega

theorem shortSibling (p a k i : Int) :
    p+4+3*k-6-3*i = (p+3*(a+k)-2) - 3*(a+i) := by omega

theorem widthAtLanding (W t col : Int)
    (inBound : col ≤ W+1) (landsOrBeyond : t+3 ≤ col) :
    t+2 ≤ W := by omega

#print axioms twoWithWidth
#print axioms atLeastOne
#print axioms twoWithSlot
#print axioms zeroForcesTooNarrow
#print axioms nestedDefectDistance
#print axioms tightExactlyOne
#print axioms chargeAfterHalving
#print axioms chargeAfterBridge
#print axioms widthCharges
#print axioms shiftedFlag
#print axioms shortSibling
#print axioms widthAtLanding

end F6
