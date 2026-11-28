import Lean

namespace Holdout696.Global

def weight (indices : List Nat) : Nat := (indices.map (2^·)).sum

theorem weightDivisible (e : Nat) (indices : List Nat)
    (bound : ∀ i ∈ indices, e≤i) : 2^e ∣ weight indices := by
  induction indices with
  | nil => simp [weight]
  | cons a tail ih =>
    have ha : e≤a := bound a List.mem_cons_self
    have ht := ih (fun i h => bound i (List.mem_cons_of_mem a h))
    have head : 2^e ∣ 2^a := by
      refine ⟨2^(a-e), ?_⟩
      rw [← Nat.pow_add]
      congr 1
      omega
    exact Nat.dvd_add head ht

theorem weightBit (indices : List Nat) (increasing : indices.Pairwise (· < ·)) (j : Nat) :
    (weight indices).testBit j = indices.contains j := by
  induction indices with
  | nil => simp [weight]
  | cons e rest ih =>
    obtain ⟨before,sorted⟩ := List.pairwise_cons.mp increasing
    obtain ⟨n,tailValue⟩ := weightDivisible (e+1) rest (fun i hi => by have := before i hi; omega)
    have ht := ih sorted
    have lo : 2^e < 2^(e+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have formula : weight (e::rest) = 2^(e+1)*n+2^e := by
      change 2^e+weight rest=_
      rw [tailValue,Nat.add_comm]
    rw [formula,Nat.testBit_two_pow_mul_add n lo]
    by_cases low : j<e+1
    · have absent : j∉rest := fun h => by have := before j h; omega
      simp [low, Nat.testBit_two_pow, absent, eq_comm]
    · have high : e+1≤j := by omega
      have back : (weight rest).testBit j = n.testBit (j-(e+1)) := by
        rw [tailValue,Nat.testBit_two_pow_mul]
        simp [high]
      have distinct : j≠e := by omega
      simp [low, ← back, ht, distinct]

/-- A right clock plus one determines every exponent of an increasing
string of dyadic left intervals, including the first positive delay. -/
theorem binaryClockDigits {clock : Nat} {indices : List Nat}
    (sorted : indices.Pairwise (· < ·)) (sum_eq : weight indices = clock+1) (j : Nat) :
    (clock+1).testBit j = true ↔ j∈indices := by
  rw [← sum_eq,weightBit indices sorted j]
  simp

theorem increasingFromSuccessors {x y : Nat} {rest : List Nat}
    (lt : x<y) (tail : (y::rest).Pairwise (· < ·)) :
    (x::y::rest).Pairwise (· < ·) := by
  refine List.pairwise_cons.mpr ⟨?_,tail⟩
  intro z hz
  rcases List.mem_cons.mp hz with eq | mem
  · simpa [eq] using lt
  · exact Nat.lt_trans lt ((List.pairwise_cons.mp tail).1 z mem)

def onGrid (stride w : Nat) : Prop :=
  ∀ i, i%stride ≠ 0 → w.testBit i = false

/-- Multiplication by 1+X^m cannot erase a whole congruence class modulo m.
This proves descent of the sparse-grid condition through an exact dyadic
division on the entire finite word. -/
theorem gridOfExactDivision (stride w : Nat) (positive : 0<stride)
    (aligned : onGrid stride (w ^^^ (w <<< stride))) : onGrid stride w := by
  intro i off
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have bit := aligned i off
    by_cases fits : stride≤i
    · have rem : (i-stride)%stride=i%stride := by
        calc
          (i-stride)%stride = ((i-stride)+stride)%stride := by simp
          _ = i%stride := by rw [Nat.sub_add_cancel fits]
      have lower : w.testBit (i-stride)=false := ih _ (by omega) (by rwa [rem])
      simpa [Nat.testBit_xor,Nat.testBit_shiftLeft,fits,lower] using bit
    · simpa [Nat.testBit_xor,Nat.testBit_shiftLeft,fits] using bit

#print axioms weightBit
#print axioms binaryClockDigits
#print axioms gridOfExactDivision

end Holdout696.Global
