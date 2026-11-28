import RightCycle

namespace Holdout696.Wide

/-- Cache the head distance to make each raw step use constant-time indexing. -/
structure Cursor where
  pos : Nat
  config : Inside

def cursorStep (i : Cursor) : Option (Cursor ⊕ Exit) := do
  let a ← rule i.config.state (i.config.right.headD false)
  match a.move with
  | .right =>
    return .inl ⟨i.pos+1, ⟨a.write :: i.config.passed, i.config.right.tail, a.next,
      max i.config.rightRecord (i.pos+1)⟩⟩
  | .left =>
    match i.config.passed with
    | [] => return .inr ⟨a.write :: i.config.right.tail, a.next, i.config.rightRecord⟩
    | b :: rest =>
      return .inl ⟨i.pos-1, ⟨rest, b :: a.write :: i.config.right.tail, a.next,
        i.config.rightRecord⟩⟩

def insidePosition (i : Cursor) : Prop := i.pos = i.config.passed.length

def strip : Cursor ⊕ Exit → Inside ⊕ Exit
  | .inl i => .inl i.config
  | .inr e => .inr e

theorem cursorStep_eq (i : Cursor) (h : insidePosition i) :
    (cursorStep i).map strip = localStep i.config := by
  cases i with
  | mk pos config =>
    unfold insidePosition at h
    simp only at h
    subst pos
    cases config with
    | mk passed right q hi =>
      cases hs : rule q (right.headD false) with
      | none => simp only [cursorStep, localStep, hs]; rfl
      | some a =>
        cases a with
        | mk w dir nq =>
          cases dir <;> cases passed <;>
            simp only [cursorStep, localStep, hs] <;> rfl

theorem cursorStep_valid {i j : Cursor} (hi : insidePosition i)
    (h : cursorStep i = some (.inl j)) : insidePosition j := by
  cases i with
  | mk pos config =>
    unfold insidePosition at hi
    simp only at hi
    subst pos
    cases config with
    | mk passed right q rec =>
      cases hs : rule q (right.headD false) with
      | none => simp only [cursorStep, hs, Bind.bind, Option.bind] at h; contradiction
      | some a =>
        cases a with
        | mk w dir nq =>
          cases dir <;> cases passed <;>
            simp only [cursorStep, hs, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h
          all_goals cases h <;> simp [insidePosition]

inductive Result where
  | finish (e : Exit)
  | stopped (i : Inside)
  deriving DecidableEq, Repr

def forbidden (i : Cursor) : Bool :=
  i.config.state == .f && (i.pos == 19 || i.pos+99 == i.config.rightRecord)

/-- Count defined steps through the first left exit or the first undefined rule.
    The Boolean records F at the old inner cut or its current growth-adjusted position. -/
def scan : Nat → Cursor → Option (Nat × Bool × Result)
  | 0, _ => none
  | fuel+1, i =>
    match cursorStep i with
    | none => some (0, forbidden i, .stopped i.config)
    | some (.inr e) => some (1, forbidden i, .finish e)
    | some (.inl j) => (scan fuel j).map fun (n, seen, result) => (n+1, forbidden i || seen, result)

def rawConclusion (i : Cursor) (cut : Int) (l : List Bool) (n : Nat) : Result → Prop
  | .finish e =>
    run n (place cut l i.config) = some (returnAt cut l e)
  | .stopped j =>
    run n (place cut l i.config) = some (place cut l j) ∧ step (place cut l j) = none

theorem scan_frame {fuel n : Nat} {i : Cursor} {r : Result} {seen : Bool}
    (hi : insidePosition i) (h : scan fuel i = some (n, seen, r)) (cut : Int) (l : List Bool) :
    rawConclusion i cut l n r := by
  induction fuel generalizing i n seen with
  | zero => simp [scan] at h
  | succ fuel ih =>
    have heq := cursorStep_eq i hi
    cases hs : cursorStep i with
    | none =>
      simp [hs] at heq
      simp [scan, hs] at h
      rcases h with ⟨hn, _, hr⟩
      subst n
      subst r
      simp [rawConclusion, run, step_frame, ← heq]
    | some x =>
      cases x with
      | inr e =>
        have he : some (.inr e) = localStep i.config := by simpa [hs, strip] using heq
        simp [scan, hs] at h
        rcases h with ⟨hn, _, hr⟩
        subst n
        subst r
        simp [rawConclusion, run, step_frame, ← he]
      | inl j =>
        have he : some (.inl j.config) = localStep i.config := by simpa [hs, strip] using heq
        have hj := cursorStep_valid hi hs
        cases hk : scan fuel j with
        | none => simp [scan, hs, hk] at h
        | some output =>
          rcases output with ⟨k, flag, result⟩
          simp [scan, hs, hk] at h
          rcases h with ⟨hn, _, hr⟩
          subst n
          subst r
          have ind := ih hj hk
          cases result <;> simpa [rawConclusion, run, step_frame, ← he] using ind

def atCutF (inner : Int) (c : Config) : Prop :=
  (c.head = inner ∨ c.head = c.rightRecord-99) ∧ c.state = .f ∧ inner-19 ≤ c.head

def avoids (inner : Int) : Nat → Config → Prop
  | 0, c => ¬atCutF inner c
  | n+1, c => ¬atCutF inner c ∧ ∀ c', step c = some c' → avoids inner n c'

theorem current_avoids (i : Cursor) (hi : insidePosition i) (hf : forbidden i = false)
    (cut : Int) (l : List Bool) : ¬atCutF (cut+19) (place cut l i.config) := by
  intro H
  rcases H with ⟨hp | hp, hq, _⟩
  · have hn : i.pos = 19 := by
      change cut + i.config.passed.length = cut+19 at hp
      unfold insidePosition at hi
      omega
    change i.config.state = .f at hq
    simp [forbidden, hn, hq] at hf
  · have hn : i.pos + 99 = i.config.rightRecord := by
      change cut + i.config.passed.length = cut+i.config.rightRecord-99 at hp
      unfold insidePosition at hi
      omega
    change i.config.state = .f at hq
    simp [forbidden, hn, hq] at hf

theorem scan_avoids {fuel n : Nat} {i : Cursor} {r : Result}
    (hi : insidePosition i) (h : scan fuel i = some (n, false, r)) (cut : Int) (l : List Bool) :
    avoids (cut+19) n (place cut l i.config) := by
  induction fuel generalizing i n with
  | zero => simp [scan] at h
  | succ fuel ih =>
    have heq := cursorStep_eq i hi
    cases hs : cursorStep i with
    | none =>
      simp [scan, hs] at h
      rcases h with ⟨hn, hs, _⟩
      subst n
      exact current_avoids i hi hs cut l
    | some x =>
      cases x with
      | inr e =>
        have he : some (.inr e) = localStep i.config := by simpa [hs, strip] using heq
        simp [scan, hs] at h
        rcases h with ⟨hn, hsafe, _⟩
        subst n
        refine ⟨current_avoids i hi hsafe cut l, ?_⟩
        intro c' heq'
        rw [step_frame, ← he] at heq'
        simp at heq'
        subst c'
        simp [avoids, atCutF, returnAt]
        omega
      | inl j =>
        have he : some (.inl j.config) = localStep i.config := by simpa [hs, strip] using heq
        have hj := cursorStep_valid hi hs
        cases hk : scan fuel j with
        | none => simp [scan, hs, hk] at h
        | some output =>
          rcases output with ⟨k, flag, result⟩
          simp [scan, hs, hk] at h
          rcases h with ⟨hn, hv, hr⟩
          subst n
          subst r
          have hsafe := hv
          have hjrun : scan fuel j = some (k, false, result) := by rw [← hsafe.2]; exact hk
          refine ⟨current_avoids i hi hsafe.1 cut l, ?_⟩
          intro c' heq'
          rw [step_frame, ← he] at heq'
          simp at heq'
          subst c'
          exact ih hj hjrun

#print axioms scan_frame
#print axioms scan_avoids

end Holdout696.Wide

