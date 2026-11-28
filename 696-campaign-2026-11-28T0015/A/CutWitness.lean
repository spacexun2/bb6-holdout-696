import RightCycle

namespace Holdout696.RouteA

/-- A right crossing in A carries the bit written by D1. On a 1 at the
    cut the two-step excursion returns in D, for any suffix width and record. -/
theorem guardedA (cut : Int) (record : Nat) (left right : List Bool) :
    run 2 (place cut (true :: left) ⟨[], true :: right, .a, record⟩) =
      some (place cut (false :: left) ⟨[], true :: right, .d, record⟩) := by
  simp [run, step, rule, place]
  congr 1 <;> omega

/-- A B0 contact at the cut writes one cell and exits. For a clean incoming
    scan this includes the turn whose first original zero is just left of the cut. -/
theorem adjacentB (cut : Int) (record : Nat) (left right : List Bool) :
    step (place cut left ⟨[], false :: right, .b, record⟩) =
      some (returnAt cut left ⟨true :: right, .c, record⟩) := by
  simp [step, rule, place, returnAt]

/-- On a zero at the cut, A passes the cut and D creates an F to its right. -/
theorem entriesOnZero (record : Nat) (right : List Bool) :
    localStep ⟨[], false :: right, .a, record⟩ =
      some (.inl ⟨[true], right, .b, max record 1⟩) ∧
    localStep ⟨[], false :: right, .d, record⟩ =
      some (.inl ⟨[false], right, .f, max record 1⟩) := by
  exact ⟨rfl, rfl⟩

/-- The B contact on `101100` halts regardless of both tape extensions.
    The token is created on this side of the cut. -/
theorem localHalt (cut : Int) (record : Nat) (left right : List Bool) :
    ∃ stopped,
      run 5 (place cut left ⟨[], bits "101100" ++ right, .b, record⟩) = some stopped ∧
      stopped.head = cut + 5 ∧ stopped.state = .f ∧ step stopped = none := by
  simp [run, step, rule, place, bits]
  omega

def stubStart (stub suffix : List Bool) : Config :=
  ⟨[], false :: stub ++ suffix, .a, -(Int.ofNat (stub.length + 1)),
    (Int.ofNat suffix.length) - 1⟩

/-- Stop successfully only after the stipulated transitions and with no F
    anywhere in the trace, including the final state. -/
def withoutF (boundary : Int) : Nat → Config → Option Config
  | 0, c => if c.state = .f then none else some c
  | n + 1, c =>
    if c.state = .f ∨ c.head ≤ boundary then none else (step c).bind (withoutF boundary n)

theorem withoutF_isRun {boundary : Int} {n : Nat} {start stop : Config}
    (h : withoutF boundary n start = some stop) : run n start = some stop := by
  induction n generalizing start with
  | zero =>
    unfold withoutF at h
    split at h <;> simp_all [run]
  | succ n ih =>
    unfold withoutF at h
    split at h
    · contradiction
    · cases hs : step start with
      | none => simp [hs] at h
      | some c => exact (by simpa [run, hs] using ih (by simpa [hs] using h))

def completeClean (steps : Nat) (stub suffix : List Bool) : Option (List Bool) := do
  let start := stubStart stub suffix
  let stop ← withoutF (start.head - 1) steps start
  if stop.state = .a ∧ stop.head = start.head - 1 then
    let startOfWindow := (stop.rightRecord + 1 - Int.ofNat suffix.length - stop.head).toNat
    let output := (stop.right.drop startOfWindow).take suffix.length
    if output.length = suffix.length then some output else none
  else none

def repeatA : List Nat → List Bool → Option (List Bool)
  | [], suffix => some suffix
  | steps :: rest, suffix => (completeClean steps (bits "11") suffix).bind (repeatA rest)

-- This constant comes from the independent raw blank replay in suffix_probe.py.
-- The kernel statements below are conditional on this suffix and chosen fresh stubs.
def seed155 : List Bool := bits
  "11111111110111110111011011011111011111011111011011011111111111111101111101110111111111110011111011011111001101101101111110110110110011111001111100110101111"

def source154 : List Bool := (repeatA [279, 51, 227] (seed155.drop 1)).getD []
def source155 : List Bool := (repeatA [283, 55, 231, 359, 397, 431, 161, 247, 305] seed155).getD []

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem split154 :
    let a := completeClean 355 (bits "11") source154
    let b := completeClean 9 (bits "110") source154
    source154.length = 154 ∧ source154.take 4 = bits "0110" ∧ a.isSome = true ∧
      b = some (true :: source154.drop 1) ∧ a ≠ b := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem obstruction155 :
    let start := stubStart (bits "110") source155
    let arrival := withoutF (start.head - 1) 4 start
    let arrived := arrival.getD start
    let stop := run 5 arrived
    let stopped := stop.getD start
    source155.length = 155 ∧ source155.take 6 = bits "101100" ∧
    (completeClean 19 (bits "11") source155).isSome = true ∧
    arrival.isSome = true ∧ arrived.head = 0 ∧ arrived.state = .b ∧
      stop.isSome = true ∧ stopped.head = 5 ∧
      stopped.state = .f ∧ step stopped = none := by
  decide +kernel

#print axioms guardedA
#print axioms adjacentB
#print axioms entriesOnZero
#print axioms localHalt
#print axioms withoutF_isRun
#print axioms split154
#print axioms obstruction155

end Holdout696.RouteA
