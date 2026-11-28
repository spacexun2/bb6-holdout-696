import Lean

namespace Holdout696.PairedClocks

/-- A mask for the constant and linear coefficients after setting X = 1 + Y. -/
def repairRunMask (m : Nat) : Nat :=
  match m % 4 with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | _ => 1

def repairQuotientMask (d : Nat) : Nat :=
  match min d 2 with
  | 0 => 1
  | 1 => 2
  | _ => 0

def expectedRun (d : Nat) : Nat :=
  match min d 2 with
  | 0 => 3
  | 1 => 2
  | _ => 0

private theorem residueTable : ∀ m : Fin 4, ∀ d : Fin 3,
    repairRunMask m.val = repairQuotientMask d.val ↔ m.val = expectedRun d.val := by
  decide +kernel

theorem modFour (m d : Nat) :
    repairRunMask m = repairQuotientMask d ↔ m % 4 = expectedRun d := by
  have h := residueTable ⟨m%4, Nat.mod_lt _ (by decide)⟩ ⟨min d 2, by omega⟩
  simpa [repairRunMask, repairQuotientMask, expectedRun] using h

/-- After one earlier stable repair the preceding word is divisible by Y².
Equality of the two masks is the resulting necessary condition. -/
theorem lastRepairCost {P m k : Nat} (power : P = 4 ∨ 8 ≤ P)
    (positive : 1 ≤ m) (skip : m < k) (within : k < P)
    (masks : repairRunMask m = repairQuotientMask (P-1-k)) : 8 ≤ P ∧ 5 ≤ k := by
  have residue := (modFour m (P-1-k)).mp masks
  by_cases last : k+1 = P
  · have hd : P-1-k = 0 := by omega
    simp [hd, expectedRun] at residue
    omega
  by_cases penultimate : k+2 = P
  · have hd : P-1-k = 1 := by omega
    simp [hd, expectedRun] at residue
    omega
  have hd : min (P-1-k) 2 = 2 := by omega
  simp [expectedRun,hd] at residue
  omega

theorem repairBudget (earlier : List Nat) (paid : ∀ e ∈ earlier, 2 ≤ e)
    (last : Nat) (lastCost : 5 ≤ last) :
    2*(earlier.length+1)+3 ≤ earlier.sum+last := by
  suffices h : 2*earlier.length ≤ earlier.sum by omega
  induction earlier with
  | nil => decide
  | cons e rest ih =>
    have first := paid e (by simp)
    have later := ih (fun x hx => paid x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

#print axioms modFour
#print axioms lastRepairCost
#print axioms repairBudget

end Holdout696.PairedClocks
