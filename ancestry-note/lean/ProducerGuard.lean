import Std

namespace Holdout696.Ancestry

inductive Mode where
  | boundary (pending : Bool)
  | one (pending : Bool)
  | ten (pending : Bool)
  | two (pending : Bool)
  | long
  | copy
  deriving DecidableEq, Repr

def emit : Mode → Bool → Option (Mode × List Bool)
  | .boundary a, false => some (.copy, [!a, true])
  | .boundary a, true => some (.one a, [])
  | .one a, false => some (.ten a, [])
  | .one a, true => some (.two a, [])
  | .ten _, false => none
  | .ten a, true => some (.boundary true, [a, true, true])
  | .two a, false => some (.boundary false, [!a, true, true])
  | .two a, true => some (.long, [a])
  | .long, false => some (.boundary false, [false, true, true])
  | .long, true => some (.long, [true])
  | .copy, b => some (.copy, [b])

def flush : Mode → Option (List Bool)
  | .copy => some []
  | .boundary a => some [!a, true]
  | .one _ | .ten _ => none
  | .two a => some [!a, true, true, true, true]
  | .long => some [false, true, true, true, true]

def readWord (mode : Mode) : List Bool → Option (Mode × List Bool)
  | [] => some (mode, [])
  | b :: w => do
    let (next, first) ← emit mode b
    let (last, rest) ← readWord next w
    pure (last, first ++ rest)

def T (w : List Bool) : Option (List Bool) := do
  let (mode, resultBits) ← readWord (.boundary false) w
  let suffix ← flush mode
  pure (resultBits ++ suffix)

/-- Consume the reverse of a word prefix, retaining the longest suffix
    which is a proper prefix of a prohibited factor. -/
def suffixes : List (List Bool) := [
  [true, true, true, false, false], [true, true, false, false],
  [true, false, false], [false, true, false],
  [true, false], [false, false], [false], []]

def guardStep (suffix : List Bool) (b : Bool) : Option (List Bool) :=
  let pending := b :: suffix
  if [[false, false, false], [false, true, true, true, false, false],
      [false, false, true, false]].any (fun w => w.isPrefixOf pending) then none
  else suffixes.find? (fun w => w.isPrefixOf pending)

def monitor (state : Option (List Bool)) (w : List Bool) : Option (List Bool) :=
  w.foldl (fun s b => s.bind (fun recent => guardStep recent b)) state

def accepting (state : Option (List Bool)) : Bool :=
  state.any (fun recent => recent.headD true)

def G (w : List Bool) : Prop := accepting (monitor (some []) w) = true

theorem monitor_append (s : Option (List Bool)) (u v : List Bool) :
    monitor s (u ++ v) = monitor (monitor s u) v :=
  List.foldl_append

structure Product where
  inp : List Bool
  mode : Mode
  out : Option (List Bool)
  deriving DecidableEq, Repr

def start : Product := ⟨[], .boundary false, some []⟩

def next (p : Product) (b : Bool) : Option Product := do
  let g ← guardStep p.inp b
  let (q, w) ← emit p.mode b
  pure ⟨g, q, monitor p.out w⟩

def neighbors (p : Product) : List Product := [false, true].filterMap (next p)

/-- Candidate product states, checked for closure below. -/
def states : List Product := [
  ⟨[], .boundary false, some []⟩,
  ⟨[false], .copy, some []⟩,
  ⟨[], .one false, some []⟩,
  ⟨[false, false], .copy, some [false]⟩,
  ⟨[true, false], .copy, some []⟩,
  ⟨[false], .ten false, some []⟩,
  ⟨[], .two false, some []⟩,
  ⟨[true, false, false], .copy, some [true, false]⟩,
  ⟨[false, true, false], .copy, some [false]⟩,
  ⟨[], .copy, some []⟩,
  ⟨[true, false], .boundary true, some []⟩,
  ⟨[false], .boundary false, some []⟩,
  ⟨[], .long, some [false]⟩,
  ⟨[false, true, false], .copy, some [false, true, false]⟩,
  ⟨[true, true, false, false], .copy, some []⟩,
  ⟨[true, false], .copy, some [true, false]⟩,
  ⟨[false], .copy, some [false]⟩,
  ⟨[false, true, false], .copy, some [true, false]⟩,
  ⟨[], .one true, some []⟩,
  ⟨[false, false], .copy, some []⟩,
  ⟨[true, false], .one false, some []⟩,
  ⟨[false], .boundary false, some [true, true, false, false]⟩,
  ⟨[], .long, some [true, false]⟩,
  ⟨[true, true, true, false, false], .copy, some []⟩,
  ⟨[false, false], .copy, some [false, false]⟩,
  ⟨[false], .ten true, some []⟩,
  ⟨[], .two true, some []⟩,
  ⟨[true, false, false], .copy, some []⟩,
  ⟨[false, true, false], .ten false, some []⟩,
  ⟨[true, false], .one false, some [true, true, false, false]⟩,
  ⟨[], .long, some []⟩,
  ⟨[true, false, false], .copy, some [true, false, false]⟩,
  ⟨[false, true, false], .ten false, some [true, true, false, false]⟩,
  ⟨[], .two false, some [true, true, false, false]⟩,
  ⟨[true, true, false, false], .copy, some [true, true, false, false]⟩,
  ⟨[true, true, true, false, false], .copy, some [true, true, true, false, false]⟩
]

def validExit (p : Product) : Bool :=
  !accepting (some p.inp) ||
    (match flush p.mode with
      | none => true
      | some w => accepting (monitor p.out w))

private theorem entrance : start ∈ states := by decide +kernel

private theorem closed :
    (states.all fun p => (neighbors p).all fun q => decide (q ∈ states)) = true := by
  decide +kernel

private theorem endings : states.all validExit = true := by decide +kernel

private theorem valid_transition {p q : Product} (hp : p ∈ states)
    {b : Bool} (h : next p b = some q) : q ∈ states := by
  have hb : b ∈ [false, true] := by cases b <;> decide
  have hn : q ∈ neighbors p := List.mem_filterMap.mpr ⟨b, hb, h⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp closed p hp) q hn)

private theorem rejected (w : List Bool) : monitor none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem cover_run {p : Product} (hp : p ∈ states) {w emitted : List Bool}
    {i : List Bool} {mode : Mode}
    (hi : monitor (some p.inp) w = some i)
    (ho : readWord p.mode w = some (mode, emitted)) :
    ⟨i, mode, monitor p.out emitted⟩ ∈ states := by
  induction w generalizing p i mode emitted with
  | nil =>
    simp only [monitor, List.foldl_nil, Option.some.injEq] at hi
    simp only [readWord, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    subst i
    exact hp
  | cons b w ih =>
    change monitor (guardStep p.inp b) w = some i at hi
    cases hg : guardStep p.inp b with
    | none => rw [hg, rejected] at hi; contradiction
    | some j =>
      rw [hg] at hi
      cases he : emit p.mode b with
      | none => simp [readWord, he] at ho
      | some ans =>
        obtain ⟨m, first⟩ := ans
        cases hr : readWord m w with
        | none => simp [readWord, he, hr] at ho
        | some result =>
          obtain ⟨last, rest⟩ := result
          simp [readWord, he, hr] at ho
          obtain ⟨rfl, rfl⟩ := ho
          have hs : next p b = some ⟨j, m, monitor p.out first⟩ := by
            simp [next, hg, he]
          rw [monitor_append]
          exact ih (valid_transition hp hs) hi hr

/-- The complete-record streaming map preserves the three-factor guard. -/
theorem trip_preserves_G {w v : List Bool} (hg : G w) (ht : T w = some v) : G v := by
  unfold G at hg ⊢
  cases hin : monitor (some []) w with
  | none => simp [hin, accepting] at hg
  | some recent =>
    cases hrun : readWord (.boundary false) w with
    | none => simp [T, hrun] at ht
    | some result =>
      obtain ⟨mode, resultBits⟩ := result
      cases hf : flush mode with
      | none => simp [T, hrun, hf] at ht
      | some suffix =>
        have hv : resultBits ++ suffix = v := by simpa [T, hrun, hf] using ht
        subst v
        have mem := cover_run entrance hin hrun
        have hguard := List.all_eq_true.mp endings _ mem
        rw [monitor_append]
        simpa [validExit, ← hin, hg, hf, start] using hguard

#print axioms trip_preserves_G

end Holdout696.Ancestry
