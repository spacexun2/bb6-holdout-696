import Std

namespace R02G1

def completedCalls : Nat → Nat
  | 0 => 0
  | k+1 => completedCalls k + 2^k

def completedCost : Nat → Nat
  | 0 => 0
  | k+1 => completedCost k + (12 * 2^k - 2)

theorem completedCalls_eq (k : Nat) : completedCalls k + 1 = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [completedCalls, Nat.pow_succ]
    omega

theorem completedCost_eq (k : Nat) :
    completedCost k + 2*k + 12 = 12 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [completedCost, Nat.pow_succ]
    omega

theorem clockIndexBounds (k q : Nat) (bound : q < 2^k) :
    2^k ≤ completedCalls k + q + 1 ∧ completedCalls k + q + 1 < 2^(k+1) := by
  have hs := completedCalls_eq k
  rw [Nat.pow_succ]
  omega

/-- The P costs are separate. `ones` is the number of set bits of `q`. -/
theorem beforeCut (k q ones : Nat) (bound : ones ≤ q) :
    completedCost k + (7 + 2*k + 12*q - 4*ones) =
      12*(completedCalls k + q) + 7 - 4*ones := by
  have hc := completedCost_eq k
  have hs := completedCalls_eq k
  omega

/-- In a three-chart phase, `b = 2^d` is the singleton interval's length.
    Once the displayed bounds hold, only the two clock exponents next to
    `d+1` and `d+2` are possible. The hypothesis bounds concern the
    pre-singleton part and the two parts of the defective tail. -/
theorem twoClockRange (d g high low : Nat)
    (hg : g ≤ 2^d) (hhi : high ≤ 3*2^d) (hlo : 2^d ≤ high)
    (hl : low < 2*2^d) :
    2^(d+1) ≤ g+2^d+high+low+1 ∧ g+2^d+high+low+1 < 2^(d+2) * 2 := by
  have hpos : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
  rw [show d+2 = (d+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
  omega

#print axioms completedCalls_eq
#print axioms completedCost_eq
#print axioms clockIndexBounds
#print axioms beforeCut
#print axioms twoClockRange

end R02G1
