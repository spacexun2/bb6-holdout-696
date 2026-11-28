import Lean

namespace Holdout696.PairedClocks

/-- Indices increase to the left. The delimiter is at `q`, the other
    erased hole is at `q+1`, and the last three inward reads are clipped.
    Only the far-left fresh marker correction is omitted. -/
def outsideFold (q : Nat) (z : Nat → Bool) (i : Nat) : Bool :=
  xor (xor (z i) (decide (q+4 ≤ i) && z (i-3))) (decide (i=q ∨ i=q+1))

private theorem foldBefore (q i : Nat) (z : Nat → Bool) (close : i < q) :
    outsideFold q z i = z i := by
  have h1 : ¬ q+4 ≤ i := by omega
  have h2 : ¬ (i=q ∨ i=q+1) := by omega
  simp [outsideFold,h1,h2]

private theorem foldBeyond (q i : Nat) (z : Nat → Bool) (outer : q+4 ≤ i) :
    outsideFold q z i = xor (z i) (z (i-3)) := by
  have h : ¬ (i=q ∨ i=q+1) := by omega
  simp [outsideFold,outer,h]

private theorem exchange : ∀ u v a b : Bool,
    xor (xor (xor u b) v) a = xor (xor (xor u v) a) b := by decide +kernel

/-- Swapping two designated ordinary folds only affects four columns
    adjacent to the farther fold. This is an affine identity, without an
    assumption that both orders are possible on a raw tape. -/
theorem commuteOutsideFour {a b i : Nat} (order : a < b) (z : Nat → Bool)
    (away : i < b+3 ∨ b+7 ≤ i) :
    outsideFold a (outsideFold b z) i = outsideFold b (outsideFold a z) i := by
  rcases away with close | outer
  · have h1 : ¬ b+4 ≤ i := by omega
    have h2 : i-3 < b := by omega
    change xor (xor (outsideFold b z i) (decide (a+4 ≤ i) && outsideFold b z (i-3)))
        (decide (i=a ∨ i=a+1)) =
      xor (xor (outsideFold a z i) (decide (b+4 ≤ i) && outsideFold a z (i-3)))
        (decide (i=b ∨ i=b+1))
    rw [foldBefore b _ z h2]
    simp only [outsideFold,h1,decide_false,Bool.false_and,Bool.xor_false]
    exact exchange _ _ _ _
  · rw [foldBeyond a i _ (by omega),foldBeyond b i z (by omega),
        foldBeyond b (i-3) z (by omega),foldBeyond b i _ (by omega),
        foldBeyond a i z (by omega),foldBeyond a (i-3) z (by omega)]

theorem orderCanMatter :
    outsideFold 0 (outsideFold 1 (fun _ => false)) 4 ≠
      outsideFold 1 (outsideFold 0 (fun _ => false)) 4 := by decide +kernel

#print axioms commuteOutsideFour
#print axioms orderCanMatter

end Holdout696.PairedClocks
