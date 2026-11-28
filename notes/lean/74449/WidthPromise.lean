import Std

namespace F5

inductive Column
  | openSlot
  | closeSlot
  | firstDigit
  | digit

def slots (m : Nat) : List Column :=
  (List.replicate m [Column.openSlot, Column.closeSlot]).flatten

def digits (w : Nat) : List Column :=
  Column.firstDigit :: List.replicate (w - 1) Column.digit

/-- Even on wide inputs, a DFA cannot decide if the first E ladder fits. -/
theorem noDFAOnWide
    (n : Nat) (start : Fin n) (step : Fin n → Column → Fin n)
    (accept : Fin n → Bool)
    (correct : ∀ m w : Nat, m ≥ 2 → w + 1 ≥ 2*m →
      (accept ((slots m ++ digits w).foldl step start) = true ↔ w + 1 ≥ 2*m+2)) :
    False := by
  let after (m : Nat) := (slots m).foldl step start
  have separate {m k : Nat} (hm : m ≥ 2) (lt : m < k) : after m ≠ after k := by
    intro same
    have yes := (correct m (2*k - 1) hm (by omega)).2 (by omega)
    have no := (correct k (2*k - 1) (by omega) (by omega)).1
    have ak : accept ((slots k ++ digits (2*k - 1)).foldl step start) = true := by
      rw [List.foldl_append]
      change accept ((digits (2*k - 1)).foldl step (after k)) = true
      rw [← same]
      simpa only [List.foldl_append, after] using yes
    have impossible := no ak
    omega
  let f (i : Nat) : Nat := (after (i+2)).val
  have injective {i j : Nat} (h : f i = f j) : i = j := by
    have eq : after (i+2) = after (j+2) := Fin.ext h
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · exact False.elim (separate (by omega) (by omega) eq)
    · exact same
    · exact False.elim (separate (by omega) (by omega) eq.symm)
  let xs := (List.range (n+1)).map f
  have unique : xs.Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun h e => h (injective e))
  have inside : xs ⊆ List.range n := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr ((after (i+2)).isLt)
  have tooMany : n+1 ≤ n := by
    simpa [xs] using unique.length_le_of_subset inside
  omega

theorem highCapacity (a w v : Nat) (fits : v < 2^a) (enough : a+2 ≤ w) :
    2^(a+1) ≤ 2^w - 1 - v := by
  have mono : 2^(a+2) ≤ 2^w := Nat.pow_le_pow_right (by decide) enough
  rw [Nat.pow_succ 2 (a+1), Nat.pow_succ 2 a] at mono
  rw [Nat.pow_succ 2 a]
  omega

theorem lowCapacity (a w v : Nat) (short : w ≤ a+1) :
    2^w - 1 - v < 2^(a+1) := by
  have mono : 2^w ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) short
  have positive : 0 < 2^w := Nat.two_pow_pos w
  omega

#print axioms noDFAOnWide
#print axioms highCapacity
#print axioms lowCapacity

end F5
