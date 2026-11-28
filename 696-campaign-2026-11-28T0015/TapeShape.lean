import RightCycle

namespace Holdout696

/-- Blank runs store all visited cells through the right record while the
    head is left of it. At the record itself an implicit blank is allowed. -/
def rightShape (c : Config) : Prop :=
  c.head ≤ c.rightRecord ∧
  (c.right.length : Int) ≤ c.rightRecord - c.head + 1 ∧
  (c.head < c.rightRecord → (c.right.length : Int) = c.rightRecord - c.head + 1)

theorem step_right_shape {c c' : Config} (hc : rightShape c) (hs : step c = some c') :
    rightShape c' := by
  cases c with
  | mk l r q h rec =>
    cases hRule : rule q (r.headD false) with
    | none => simp only [step, hRule, Bind.bind, Option.bind] at hs; contradiction
    | some a =>
      cases a with
      | mk w dir nq =>
        cases dir <;>
          simp only [step, hRule, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hs <;>
          subst c' <;> cases r <;>
          simp [rightShape, Int.max_def] at hc ⊢
        all_goals first | omega | (split <;> omega)

theorem run_right_shape {c c' : Config} {n : Nat}
    (hc : rightShape c) (hr : run n c = some c') : rightShape c' := by
  induction n generalizing c with
  | zero =>
    have eq : c = c' := by simpa [run] using hr
    simpa [eq] using hc
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at hr
    obtain ⟨mid, hm, hn⟩ := hr
    exact ih (step_right_shape hc hm) hn

theorem read_length_at_cut {c : Config} {width : Nat} (hc : rightShape c)
    (hwidth : 0 < width) (hhead : c.head < c.rightRecord - width + 1) :
    (c.right.drop (c.rightRecord - width + 1 - c.head).toNat).length = width := by
  have hrec : c.head < c.rightRecord := by omega
  have hlen := hc.2.2 hrec
  rw [List.length_drop]
  omega

theorem outside_word_from_cells {c : Config} {w : List Bool} (hc : rightShape c)
    (hwidth : 0 < w.length) (hhead : c.head < c.rightRecord - w.length + 1)
    (h : ∀ p : Nat, p < w.length →
      c.right.getD ((c.rightRecord - w.length + 1 - c.head).toNat + p) false = w.getD p false) :
    c.right.drop (c.rightRecord - w.length + 1 - c.head).toNat = w := by
  have hlen := read_length_at_cut hc hwidth hhead
  apply List.ext_get
  · exact hlen
  · intro p hp hp'
    have hget := h p hp'
    have hraw : (c.rightRecord - w.length + 1 - c.head).toNat + p < c.right.length := by
      have hr := hlen
      rw [List.length_drop] at hr
      omega
    simpa [List.getD, List.getElem?_eq_getElem hraw,
      List.getElem?_eq_getElem hp', List.getElem_drop] using hget

#print axioms run_right_shape
#print axioms outside_word_from_cells

end Holdout696

