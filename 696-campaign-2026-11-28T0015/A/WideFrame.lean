import RightCycle

namespace Holdout696.WideFrame

/-- The cut is offset zero. The initial rightmost record is offset `width - 1`. -/
def fromCut (width : Nat) (q : State) (window : List Bool) : Inside :=
  ⟨[], window, q, width - 1⟩

/-- An inside visit ending in a left exit has exactly the certified raw result. -/
theorem visit_from_cut {width fuel n : Nat} {q : State} {window : List Bool} {e : Exit}
    (h : visit fuel (fromCut width q window) = some (n, e))
    (cut : Int) (exterior : List Bool) :
    run n (place cut exterior (fromCut width q window)) = some (returnAt cut exterior e) :=
  visit_frame h cut exterior

/-- The two steps of a guarded A1 entry cross back over the cut in D.
The right tape and record stay fixed, and the guard is rewritten to zero. -/
theorem guarded_a1_echo (width : Nat) (cut : Int) (exterior tail : List Bool) :
    run 2 (place cut (true :: exterior) (fromCut width .a (true :: tail))) =
      some (place cut (false :: exterior) (fromCut width .d (true :: tail))) := by
  simp [fromCut, run, step, rule, place]
  congr 1 <;> omega

/-- Replay a certified D visit after the A1 echo, with the final exterior
accounting for the guard write. -/
theorem visit_from_guarded_a1 {width fuel n : Nat} {tail : List Bool} {e : Exit}
    (h : visit fuel (fromCut width .d (true :: tail)) = some (n, e))
    (cut : Int) (exterior : List Bool) :
    run (2 + n) (place cut (true :: exterior) (fromCut width .a (true :: tail))) =
      some (returnAt cut (false :: exterior) e) := by
  rw [run_add, guarded_a1_echo]
  simpa using visit_frame h cut (false :: exterior)

/-- Replay ends at a genuine F0, at the cut plus the local head offset. -/
private theorem lift_f0 {n : Nat} {start : Config} {j : Inside}
    (cut : Int) (exterior : List Bool)
    (h : run n start = some (place cut exterior j))
    (hState : j.state = .f) (hRead : j.right.headD false = false) :
    ∃ stopped, run n start = some stopped ∧
      stopped.head = cut + (j.passed.length : Int) ∧ stopped.state = .f ∧
      stopped.right.headD false = false ∧ step stopped = none := by
  refine ⟨place cut exterior j, h, rfl, hState, hRead, ?_⟩
  simp only [step, place, hState, hRead, rule]
  rfl

/-- Only the final inside state is required to be F0. In particular, this
also lifts a trace that starts in B, D, or A and creates F inside the window. -/
theorem fatal_from_cut {width n : Nat} {q : State} {window : List Bool} {j : Inside}
    (h : stay n (fromCut width q window) = some j)
    (hState : j.state = .f) (hRead : j.right.headD false = false)
    (cut : Int) (exterior : List Bool) :
    ∃ stopped, run n (place cut exterior (fromCut width q window)) = some stopped ∧
      stopped.head = cut + (j.passed.length : Int) ∧ stopped.state = .f ∧
      stopped.right.headD false = false ∧ step stopped = none :=
  lift_f0 cut exterior (stay_frame h cut exterior) hState hRead

/-- An F0 reached by the D trace after the A1 echo has the same offset
from the original cut and occurs two raw transitions later. -/
theorem fatal_from_guarded_a1 {width n : Nat} {tail : List Bool} {j : Inside}
    (h : stay n (fromCut width .d (true :: tail)) = some j)
    (hState : j.state = .f) (hRead : j.right.headD false = false)
    (cut : Int) (exterior : List Bool) :
    ∃ stopped,
      run (2 + n) (place cut (true :: exterior) (fromCut width .a (true :: tail))) =
        some stopped ∧
      stopped.head = cut + (j.passed.length : Int) ∧ stopped.state = .f ∧
      stopped.right.headD false = false ∧ step stopped = none := by
  apply lift_f0 cut (false :: exterior) _ hState hRead
  rw [run_add, guarded_a1_echo]
  simpa using stay_frame h cut (false :: exterior)

/-- D1 followed by A1 returns to the cut in B after visiting offset 1. -/
theorem d_on_11_bounce (record : Nat) (tail : List Bool) :
    stay 2 ⟨[], true :: true :: tail, .d, record⟩ =
      some ⟨[], true :: true :: tail, .b, max record 1⟩ := rfl

/-- On `111`, B, D, and F join at B on offset 1 with a zero behind the
head. If offsets 1 and 2 are already in the record, all fields agree. -/
theorem prefix111_collapse (record : Nat) (tail : List Bool) (hRecord : 2 ≤ record) :
    let window := true :: true :: true :: tail
    let joined : Inside := ⟨[false], true :: true :: tail, .b, record⟩
    stay 3 ⟨[], window, .b, record⟩ = some joined ∧
    stay 5 ⟨[], window, .d, record⟩ = some joined ∧
    stay 1 ⟨[], window, .f, record⟩ = some joined := by
  have hOne : max record 1 = record := Nat.max_eq_left (by omega)
  have hTwo : max record 2 = record := Nat.max_eq_left hRecord
  simp [stay, localStep, rule, hOne, hTwo]

/-- The guarded A1 entry joins the same B configuration as D after two
additional raw steps, with the rewritten outside guard. -/
theorem guarded_a1_prefix111_collapse (width : Nat) (cut : Int)
    (exterior tail : List Bool) (hRecord : 2 ≤ width - 1) :
    run 7 (place cut (true :: exterior) (fromCut width .a (true :: true :: true :: tail))) =
      some (place cut (false :: exterior) ⟨[false], true :: true :: tail, .b, width - 1⟩) := by
  change run (2 + 5)
    (place cut (true :: exterior) (fromCut width .a (true :: true :: true :: tail))) = _
  rw [run_add, guarded_a1_echo]
  simpa [fromCut] using
    stay_frame (prefix111_collapse (width - 1) tail hRecord).2.1 cut (false :: exterior)

end Holdout696.WideFrame
