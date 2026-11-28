import Adic.Basic

namespace H1

/-- A returning certificate checks a complete positional-digit endpoint. -/
def advance (t : Adic.Tab) (k leaf fuel : Nat) (c : Nat) (ds : List Nat) :
    Option (Nat × List Nat) :=
  match Adic.solve t leaf fuel true c (Adic.low k ds) k with
  | .go j b => (Adic.shr k (Adic.mulAdd k (3 ^ k) ds b)).map (j, ·)
  | _ => none

theorem advance_sound (t : Adic.Tab) (k leaf fuel : Nat) (hk : 1 ≤ k)
    {c j : Nat} {ds es : List Nat}
    (h : advance t k leaf fuel c ds = some (j, es)) :
    Adic.iter t k (c, Adic.val k ds) = some (j, Adic.val k es) := by
  unfold advance at h
  generalize res : Adic.solve t leaf fuel true c (Adic.low k ds) k = a at h
  cases a with
  | halt => cases h
  | out => cases h
  | go dest b =>
    cases hs : Adic.shr k (Adic.mulAdd k (3 ^ k) ds b) with
    | none => simp [hs] at h
    | some v =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have spec := Adic.solve_sound t leaf fuel true c (Adic.low k ds) k
        (Adic.val k ds) (Adic.low_mod k hk ds)
      obtain ⟨n, step, exactValue⟩ := spec.1 dest b res
      have value := Adic.val_shr k hs
      rw [Adic.val_mulAdd, ← exactValue rfl, Nat.mul_comm,
        Nat.mul_div_cancel _ (Nat.pow_pos (by decide))] at value
      simpa [value] using step

/-- An independently accepted suffix can be prepended by one checked block. -/
theorem prepend (t : Adic.Tab) (k leaf fuel : Nat) (hk : 1 ≤ k)
    {c j : Nat} {ds es : List Nat}
    (h : advance t k leaf fuel c ds = some (j, es))
    (later : Adic.MeetsHalt t (j, Adic.val k es)) :
    Adic.MeetsHalt t (c, Adic.val k ds) :=
  Adic.meets_of_iter (advance_sound t k leaf fuel hk h) later

end H1

#print axioms H1.advance_sound
#print axioms H1.prepend
