import TripTransducer

namespace Holdout696.TripTransducer

theorem step_head_delta {a b : Config} (h : step a = some b) :
    b.head = a.head-1 ∨ b.head = a.head+1 := by
  cases a with
  | mk l r q p rec =>
    cases hr : rule q (r.headD false) with
    | none => simp only [step, hr, Bind.bind, Option.bind] at h; contradiction
    | some op =>
      cases op with
      | mk w dir nq =>
        cases dir <;>
          simp only [step, hr, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h <;>
          subst b
        · left; rfl
        · right; rfl

theorem run_head_lower {a b : Config} {n : Nat} (h : run n a = some b) :
    a.head - n ≤ b.head := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := by simpa [run] using h
    simp [eq]
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hb⟩ := h
    have H := ih hb
    rcases step_head_delta hm with d|d <;> omega

theorem f_step_right {a b : Config} (h : step a = some b) (hf : a.state = .f) :
    b.head = a.head+1 := by
  cases a with
  | mk l r q p rec =>
    change q = .f at hf
    subst q
    cases hz : r.headD false
    · simp only [step, hz, rule, Bind.bind, Option.bind] at h; contradiction
    · simp only [step, hz, rule, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
      subst b
      rfl

/-- Moving back by one cell per defined step forces every step to be leftward. -/
theorem tight_left_prefix {start finish mid : Config} {n t : Nat}
    (complete : run n start = some finish) (span : finish.head = start.head-n)
    (before : run t start = some mid) (ht : t < n) :
    mid.state ≠ .f ∧ ∃ next, step mid = some next ∧ next.head = mid.head-1 := by
  have split : n = t+((n-t-1)+1) := by omega
  have done := complete
  rw [split, run_add, before] at done
  simp only [Option.bind_some] at done
  rw [run, Option.bind_eq_some_iff] at done
  obtain ⟨next, hn, hr⟩ := done
  have ha := run_head_lower before
  have hb := run_head_lower hr
  have hl : next.head = mid.head-1 := by
    rcases step_head_delta hn with hd|hd
    · exact hd
    · omega
  refine ⟨?_,next,hn,hl⟩
  intro hf
  have hright := f_step_right hn hf
  omega

theorem return_never_f (q : State) (hq : isReturn q) (rev : List Atom)
    (l w : List Bool) (h record : Int) (t : Nat) (ht : t < retTotal rev)
    {m : Config}
    (hm : run t (leftInput q h record (rev.flatMap pushed ++ l) w) = some m) :
    m.state ≠ .f ∧ ∃ next, step m = some next ∧ next.head = m.head-1 := by
  have full := return_stack q hq rev l w h record
  exact tight_left_prefix full rfl hm ht

#print axioms return_never_f

end Holdout696.TripTransducer

