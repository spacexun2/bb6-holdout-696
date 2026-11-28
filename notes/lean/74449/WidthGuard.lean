import Std

namespace F4WidthGuard

inductive Column
  | openSlot
  | closeSlot
  | firstDigit
  | digit

def stackWord (m : Nat) : List Column :=
  (List.replicate m [Column.openSlot, Column.closeSlot]).flatten

def suffix (w : Nat) : List Column :=
  Column.firstDigit :: List.replicate (w - 1) Column.digit

theorem noDFA
    (n : Nat) (q₀ : Fin n) (step : Fin n → Column → Fin n) (accept : Fin n → Bool)
    (correct : ∀ m w : Nat, m ≥ 2 → w ≥ 1 →
      (accept ((stackWord m ++ suffix w).foldl step q₀) = true ↔ w + 1 ≥ 2 * m)) :
    False := by
  let after (m : Nat) := (stackWord m).foldl step q₀
  have separate {m k : Nat} (hm : m ≥ 2) (hlt : m < k) : after m ≠ after k := by
    intro e
    have am := (correct m (2*m - 1) hm (by omega)).2 (by omega)
    have ak : accept ((stackWord k ++ suffix (2*m - 1)).foldl step q₀) = true := by
      rw [List.foldl_append]
      change accept ((suffix (2*m - 1)).foldl step (after k)) = true
      rw [← e]
      simpa only [List.foldl_append, after] using am
    have := (correct k (2*m - 1) (by omega) (by omega)).1 ak
    omega
  let f (i : Nat) : Nat := (after (i+2)).val
  have same {i j : Nat} (h : f i = f j) : i = j := by
    have e : after (i+2) = after (j+2) := Fin.ext h
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · exact False.elim (separate (by omega) (by omega) e)
    · exact eq
    · exact False.elim (separate (by omega) (by omega) e.symm)
  let xs := (List.range (n+1)).map f
  have nd : xs.Nodup := List.pairwise_map.mpr (List.nodup_range.imp fun h e => h (same e))
  have inside : xs ⊆ List.range n := by
    intro v hv
    obtain ⟨i, _, e⟩ := List.mem_map.mp hv
    rw [← e, List.mem_range]
    exact (after (i+2)).isLt
  have impossible : n+1 ≤ n := by simpa [xs] using nd.length_le_of_subset inside
  omega

#print axioms noDFA

end F4WidthGuard
