import RightCycle

namespace Holdout696.SidecarB

/-- The two P=4 seeds differ only in which second hole follows the old outer marker 44. -/
def seed (nextMarker : Nat) : Config :=
  let holes := [0, 5, 30, 31, 43, 44, nextMarker, 95, 96, 111, 112,
    127, 128, 143, 144, 159, 160]
  ⟨[], (List.range 161).map (fun p => !(holes.contains p)), .a, 0, 0⟩

/-- Record the first forward B0 and run back to the fresh blank.
    Reject any F state, even one about to read 1. -/
def ordinaryTrip (left : Int) :
    Nat → Nat → Option (Nat × Int) → Config → Option (Nat × Nat × Int × Config)
  | 0, _, _, _ => none
  | fuel + 1, elapsed, fold, c =>
    if c.head == left - 1 && c.state == .a && c.right.headD false == false then
      fold.map fun (when, atCell) => (elapsed, when, atCell, c)
    else if c.state == .f then none
    else
      let first :=
        if fold.isNone && c.state == .b && c.right.headD false == false then
          some (elapsed, c.head - 1)
        else fold
      (step c).bind (ordinaryTrip left fuel (elapsed + 1) first)

def trace :
    Nat → Nat → Config → Option (List (Nat × Nat × Int × Int × Nat))
  | 0, _, _ => some []
  | count + 1, elapsed, c => do
    let (duration, t, fold, next) ← ordinaryTrip c.head 1024 0 none c
    let endStep := elapsed + duration
    let rest ← trace count endStep next
    return (elapsed, elapsed + t, c.head, fold, endStep) :: rest

def holes (c : Config) (first : Int) (width : Nat) : List Int :=
  (List.range width).filterMap fun (offset : Nat) =>
    let p := first + (offset : Int)
    if c.right[(p - c.head).toNat]?.getD false then none else some p

def atStep (nextMarker steps : Nat) (first : Int) (width : Nat) :
    Option (State × Int × List Int) :=
  (run steps (seed nextMarker)).map fun c => (c.state, c.head, holes c first width)

def cyclic9 (anchor : Int) (positions : List Int) : Nat :=
  positions.foldl (fun acc p => acc ^^^ (1 <<< (((anchor - p).toNat / 3) % 9))) 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem same_root :
    atStep 50 114 5 40 = some (.a, -2, [5, 27, 43, 44]) ∧
    atStep 77 114 5 40 = some (.a, -2, [5, 27, 43, 44]) ∧
    atStep 50 114 44 52 = some (.a, -2, [44, 50, 95]) ∧
    atStep 77 114 44 52 = some (.a, -2, [44, 77, 95]) ∧
    cyclic9 95 [44, 50, 95] = 321 ∧ cyclic9 95 [44, 77, 95] = 321 := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem early_folds :
    trace 11 0 (seed 50) = some [
      (0, 79, 0, 30, 111), (111, 112, -1, -1, 114),
      (114, 226, -2, 43, 273), (273, 274, -3, -3, 276),
      (276, 532, -4, 95, 633), (633, 916, -5, 111, 1034),
      (1034, 1035, -6, -6, 1037), (1037, 1356, -7, 127, 1492),
      (1492, 1583, -8, 40, 1633), (1633, 1634, -9, -9, 1636),
      (1636, 1700, -10, 27, 1739)] := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem late_folds :
    trace 11 0 (seed 77) = some [
      (0, 79, 0, 30, 111), (111, 112, -1, -1, 114),
      (114, 226, -2, 43, 273), (273, 274, -3, -3, 276),
      (276, 532, -4, 95, 633), (633, 916, -5, 111, 1034),
      (1034, 1035, -6, -6, 1037), (1037, 1356, -7, 127, 1492),
      (1492, 1832, -8, 143, 1985), (1985, 1986, -9, -9, 1988),
      (1988, 2052, -10, 27, 2091)] := by
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem marker_swap_and_singleton :
    atStep 50 276 24 27 = some (.a, -4, [24, 27, 40, 50]) ∧
    atStep 77 276 24 54 = some (.a, -4, [24, 27, 40, 77]) ∧
    atStep 50 1492 27 15 = some (.a, -8, [27, 31, 34, 37, 40, 41]) ∧
    atStep 50 1636 27 18 = some (.a, -10, [27, 28, 44]) ∧
    atStep 50 1739 21 24 = some (.a, -11, [21, 44]) ∧
    atStep 77 1988 27 14 = some (.a, -10, [27, 28, 40]) ∧
    atStep 77 2091 21 20 = some (.a, -11, [21, 40]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms same_root
#print axioms early_folds
#print axioms late_folds
#print axioms marker_swap_and_singleton

end Holdout696.SidecarB
