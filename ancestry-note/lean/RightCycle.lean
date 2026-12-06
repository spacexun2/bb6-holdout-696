import Std

namespace Holdout696

inductive State where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

inductive Direction where
  | left | right
  deriving DecidableEq, Repr

structure Instruction where
  write : Bool
  move : Direction
  next : State

def rule : State → Bool → Option Instruction
  | .a, false => some ⟨true, .right, .b⟩
  | .a, true  => some ⟨true, .left, .b⟩
  | .b, false => some ⟨true, .left, .c⟩
  | .b, true  => some ⟨false, .right, .d⟩
  | .c, false => some ⟨false, .left, .e⟩
  | .c, true  => some ⟨true, .left, .a⟩
  | .d, false => some ⟨false, .right, .f⟩
  | .d, true  => some ⟨true, .right, .a⟩
  | .e, false => some ⟨true, .left, .e⟩
  | .e, true  => some ⟨false, .left, .a⟩
  | .f, false => none
  | .f, true  => some ⟨false, .right, .b⟩

/-- The right list includes the scanned cell. Both lists have implicit blank tails. -/
structure Config where
  left : List Bool
  right : List Bool
  state : State
  head : Int
  rightRecord : Int
  deriving DecidableEq, Repr

def step (c : Config) : Option Config := do
  let a ← rule c.state (c.right.headD false)
  match a.move with
  | .left =>
    return ⟨c.left.tail, c.left.headD false :: a.write :: c.right.tail,
            a.next, c.head - 1, c.rightRecord⟩
  | .right =>
    return ⟨a.write :: c.left, c.right.tail, a.next, c.head + 1, max c.rightRecord (c.head + 1)⟩

theorem right_entry_types {q : State} {b : Bool} {a : Instruction}
    (h : rule q b = some a) (dir : a.move = .right) :
    (a.next = .a ∧ a.write = true) ∨ a.next = .b ∨ a.next = .d ∨ a.next = .f := by
  cases q <;> cases b <;> simp [rule] at h <;> subst a <;> simp_all

def run : Nat → Config → Option Config
  | 0, c => some c
  | n + 1, c => (step c).bind (run n)

/-- A visit has a fixed left cut until it exits. The local tape to its left is
    only the portion between the cut and the current head. -/
structure Inside where
  passed : List Bool
  right : List Bool
  state : State
  rightRecord : Nat
  deriving DecidableEq, Repr

structure Exit where
  suffix : List Bool
  state : State
  rightRecord : Nat
  deriving DecidableEq, Repr

def localStep (i : Inside) : Option (Inside ⊕ Exit) := do
  let a ← rule i.state (i.right.headD false)
  match a.move with
  | .right =>
    return .inl ⟨a.write :: i.passed, i.right.tail, a.next, max i.rightRecord (i.passed.length + 1)⟩
  | .left =>
    match i.passed with
    | [] => return .inr ⟨a.write :: i.right.tail, a.next, i.rightRecord⟩
    | b :: rest => return .inl ⟨rest, b :: a.write :: i.right.tail, a.next, i.rightRecord⟩

def visit : Nat → Inside → Option (Nat × Exit)
  | 0, _ => none
  | n + 1, i =>
    match localStep i with
    | none => none
    | some (.inr e) => some (1, e)
    | some (.inl j) => (visit n j).map fun (k, e) => (k + 1, e)

def place (cut : Int) (exterior : List Bool) (i : Inside) : Config :=
  ⟨i.passed ++ exterior, i.right, i.state, cut + i.passed.length, cut + i.rightRecord⟩

def returnAt (cut : Int) (exterior : List Bool) (e : Exit) : Config :=
  ⟨exterior.tail, exterior.headD false :: e.suffix, e.state, cut - 1, cut + e.rightRecord⟩

/-- The closed visit is exact for every left exterior and translated cut. -/
theorem step_frame (cut : Int) (exterior : List Bool) (i : Inside) :
    step (place cut exterior i) =
      (localStep i).map (fun r => r.elim (place cut exterior) (returnAt cut exterior)) := by
  cases i with
  | mk past right q hi =>
    cases h : rule q (right.headD false) with
    | none => simp only [step, place, localStep, h]; rfl
    | some a =>
      cases a with
      | mk b dir next =>
        cases dir <;> cases past <;>
          simp only [step, place, localStep, h, List.nil_append, List.cons_append,
                     List.headD_cons, List.tail_cons, List.length_nil, List.length_cons,
                     Int.natCast_succ, Int.natCast_zero, Int.add_zero]
        all_goals simp [place, returnAt, Int.add_assoc]
        all_goals first | omega | (simp only [Nat.max_def, Int.max_def]; split <;> split <;> omega)

theorem visit_frame {fuel n : Nat} {i : Inside} {e : Exit}
    (h : visit fuel i = some (n, e)) (cut : Int) (exterior : List Bool) :
    run n (place cut exterior i) = some (returnAt cut exterior e) := by
  induction fuel generalizing i n with
  | zero => simp [visit] at h
  | succ fuel ih =>
    cases hs : localStep i with
    | none => simp [visit, hs] at h
    | some s =>
      cases s with
      | inr ex =>
        simp [visit, hs] at h
        rcases h with ⟨rfl, rfl⟩
        simp [run, step_frame, hs]
      | inl j =>
        cases hv : visit fuel j with
        | none => simp [visit, hs, hv] at h
        | some result =>
          rcases result with ⟨k, ex⟩
          simp [visit, hs, hv] at h
          rcases h with ⟨rfl, rfl⟩
          simpa [run, step_frame, hs] using ih hv

theorem run_add (n m : Nat) (c : Config) :
    run (n + m) c = (run n c).bind (run m) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : step c <;> simp [run, h, ih]

def fromWindow (q : State) (w : List Bool) : Inside :=
  ⟨[], w, q, 99⟩

def bits (s : String) : List Bool :=
  s.toList.map (· == '1')

def finalWindow (e : Exit) : List Bool :=
  e.suffix.drop (e.rightRecord - 99)

def windows : List String := [
  "1111111111101111101110111111111110011111011011111001101101101111110110110110011111001111100110101111",
  "1111111101101101100110111111110111111111011011111001101101101111110110110110011111001111100110101111",
  "1111101111111111111110111111110111111111011011111001101101101111110110110110011111001111100110101111",
  "1101101111111111110110111110110111111011111011011111101101101111110110110110011111001111100110101111",
  "1111101111111110111110110111110111011011011111011101111111101110111111111111111111001111100110101111",
  "1101101111110110110111110110110011111111011011001101111101100110111111111111111011111111100110101111",
  "1111101110111111110110111111111111111111011011001101111101100110111111111111111011111111100110101111",
  "1101100110111110111110111111111111111011111111111101111101100110111111111111111011111111100110101111",
  "1111111110111110111110111111111111111011111111111101111101100110111111111111111011111111100110101111",
  "1111110110110110110110111111111111011011111111101101101111111110111111111111111011111111100110101111",
  "1110111111111111111110111111111011111011111101111111101111110110111111111111011011111101111110101111",
  "1011111111111111011011111101101101101110110111110110111011111011111111101111101110110111011011101111"
]

def window (i : Fin 12) : List Bool :=
  bits (windows.getD i.val "")

def next (i : Fin 12) : Fin 12 :=
  ⟨(i.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

def growth (i : Fin 12) : Nat :=
  if i.val < 10 then 0 else 2

def report (q : State) (i : Fin 12) : Option (List Bool × Nat × Nat) :=
  (visit 400 (fromWindow q (window i))).map
    (fun (_, e) => (finalWindow e, e.rightRecord, e.suffix.length))

def successor (i : Fin 12) : List Bool × Nat × Nat :=
  (window (next i), 99 + growth i, 100 + growth i)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem kernel_table :
    (∀ i : Fin 12, (window i).length = 100 ∧ (window i).headD false = true ∧
      report .b i = some (successor i) ∧ report .d i = some (successor i)) ∧
    ((List.finRange 12).map window).Nodup := by
  decide +kernel

theorem lift_successor (q : State) (i : Fin 12) (h : report q i = some (successor i))
    (cut : Int) (exterior : List Bool) :
    ∃ n e, 0 < n ∧ finalWindow e = window (next i) ∧ e.rightRecord = 99 + growth i ∧
      e.suffix.length = 100 + growth i ∧
      run n (place cut exterior (fromWindow q (window i))) = some (returnAt cut exterior e) := by
  unfold report successor at h
  cases hv : visit 400 (fromWindow q (window i)) with
  | none => simp [hv] at h
  | some val =>
    rcases val with ⟨n, e⟩
    simp [hv] at h
    have hn : 0 < n := by
      unfold visit at hv
      split at hv
      · contradiction
      · simp at hv; omega
      · rename_i j _
        cases hx : visit 399 j with
        | none => simp [hx] at hv
        | some p => cases p; simp [hx] at hv; omega
    exact ⟨n, e, hn, h.1, h.2.1, h.2.2, visit_frame hv cut exterior⟩

theorem verified_visit (q : State) (hq : q = .b ∨ q = .d) (i : Fin 12)
    (cut : Int) (exterior : List Bool) :
    ∃ n e, 0 < n ∧ finalWindow e = window (next i) ∧ e.rightRecord = 99 + growth i ∧
      e.suffix.length = 100 + growth i ∧
      run n (place cut exterior (fromWindow q (window i))) = some (returnAt cut exterior e) := by
  apply lift_successor
  rcases hq with rfl | rfl
  · exact (kernel_table.1 i).2.2.1
  · exact (kernel_table.1 i).2.2.2

def safeTokenPhases : List Nat := [0, 1, 2, 4, 6, 8, 9, 10]

def exitsCycle (q : State) (i : Fin 12) : Bool :=
  match report q i with
  | none => false
  | some (w, _, _) => (List.finRange 12).all (fun j => w != window j)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem token_table : ∀ i : Fin 12,
    if i.val = 7 then report .f i = none
    else if i.val ∈ safeTokenPhases then report .f i = some (successor i)
    else exitsCycle .f i = true := by
  decide +kernel

/-- An A arrival across the cut follows D reading 1 on its left.
    Its two-step echo presents exactly the D entrance to the same suffix. -/
theorem absorbEcho (cut : Int) (exterior suffix : List Bool) :
    run 2 (place cut (true :: exterior) (fromWindow .a (true :: suffix))) =
      some (place cut (false :: exterior) (fromWindow .d (true :: suffix))) := by
  simp [run, step, rule, place, fromWindow]
  congr 1 <;> omega

theorem cycle_visit_a (i : Fin 12) (cut : Int) (exterior : List Bool) :
    ∃ n e, 2 < n ∧ finalWindow e = window (next i) ∧ e.rightRecord = 99 + growth i ∧
      e.suffix.length = 100 + growth i ∧
      run n (place cut (true :: exterior) (fromWindow .a (window i))) =
        some (returnAt cut (false :: exterior) e) := by
  have hhead := (kernel_table.1 i).2.1
  cases hw : window i with
  | nil => simp [hw] at hhead
  | cons b suffix =>
    have hb : b = true := by simpa [hw] using hhead
    subst b
    obtain ⟨n, e, hn, hwnd, hrec, hlen, hr⟩ := verified_visit .d (Or.inr rfl) i cut (false :: exterior)
    refine ⟨2+n, e, by omega, hwnd, hrec, hlen, ?_⟩
    rw [run_add, absorbEcho]
    simpa [hw] using hr

def stay : Nat → Inside → Option Inside
  | 0, i => some i
  | n + 1, i =>
    match localStep i with
    | some (.inl j) => stay n j
    | _ => none

theorem stay_frame {n : Nat} {i j : Inside} (h : stay n i = some j)
    (cut : Int) (exterior : List Bool) :
    run n (place cut exterior i) = some (place cut exterior j) := by
  induction n generalizing i with
  | zero => simp [stay] at h; subst i; rfl
  | succ n ih =>
    cases hs : localStep i with
    | none => simp [stay, hs] at h
    | some result =>
      cases result with
      | inr e => simp [stay, hs] at h
      | inl k => exact (by simpa [run, step_frame, hs] using ih (by simpa [stay, hs] using h))

def dangerEntry : Inside := fromWindow .f (window ⟨7, by decide⟩)

def beforeDanger (cut : Int) (exterior : List Bool) : Config :=
  ⟨exterior, true :: false :: dangerEntry.right, .b, cut - 2, cut + 99⟩

theorem trigger_danger (cut : Int) (exterior : List Bool) :
    run 2 (beforeDanger cut exterior) =
      some (place cut (false :: false :: exterior) dangerEntry) := by
  simp [beforeDanger, dangerEntry, fromWindow, place, run, step, rule]
  congr 1 <;> omega

theorem danger_visit (cut : Int) (exterior : List Bool) :
    ∃ c, run 6 (place cut exterior dangerEntry) = some c ∧
      c.head = cut + 6 ∧ c.state = .f ∧ c.right.headD false = false ∧ step c = none := by
  let j := (stay 6 dangerEntry).getD dangerEntry
  have h : stay 6 dangerEntry = some j := by decide +kernel
  have hlen : j.passed.length = 6 := by decide +kernel
  have hstate : j.state = .f := by decide +kernel
  have hbit : j.right.headD false = false := by decide +kernel
  refine ⟨place cut exterior j, stay_frame h cut exterior, ?_, hstate, hbit, ?_⟩
  · simp [place, hlen]
  · change (do
      let a ← rule j.state (j.right.headD false)
      match a.move with
      | .left => some _
      | .right => some _) = none
    rw [hstate, hbit]
    rfl

#print axioms kernel_table
#print axioms token_table
#print axioms cycle_visit_a
#print axioms danger_visit

end Holdout696
