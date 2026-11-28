import Oriented121

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.Wide

def smallCascade : Config :=
  let holes : List Int := [-32,-3,0,4,5,8,18]
  let tape := (List.range 57).map (fun j => !(holes.contains (Int.ofNat j-32)))
  ⟨[], tape, .a, -32, 24⟩

def lateTailCascade : Config :=
  let holes : List Int := [-68,-3,0,4,7,10,13,14,20,42,94]
  let tape := (List.range 164).map (fun j => !(holes.contains (Int.ofNat j-68)))
  ⟨[], tape ++ selected121 5, .a, -68, 216⟩

def relHoles (c : Config) (lo : Int) (width : Nat) : List Int :=
  (List.range width).filterMap (fun j =>
    let i := lo + Int.ofNat j
    if c.right.getD (i-c.head).toNat false then none else some i)

set_option maxRecDepth 46000 in
set_option maxHeartbeats 0 in
theorem oriented_seed_halts_after_first_merge :
    let afterMerge := (run 262 smallCascade).getD smallCascade
    let beforeF := (run 884 smallCascade).getD smallCascade
    let stopped := (run 989 smallCascade).getD smallCascade
    run 262 smallCascade = some afterMerge ∧ afterMerge.state = .a ∧
      relHoles afterMerge (-3) 22 = [-3,8,18] ∧
    run 884 smallCascade = some beforeF ∧ beforeF.state = .a ∧
      relHoles beforeF (-3) 13 = [-3,-1,2,5,8,9] ∧
    run 989 smallCascade = some stopped ∧ stopped.state = .f ∧ stopped.head = 9 ∧
      step stopped = none := by decide +kernel

set_option maxRecDepth 76000 in
set_option maxHeartbeats 0 in
theorem same_recurrent_right_seed_allows_synthetic_left_halt :
    let stopped := (run 6259 lateTailCascade).getD lateTailCascade
    run 6259 lateTailCascade = some stopped ∧ stopped.state = .f ∧ stopped.head = 21 ∧
      step stopped = none := by decide +kernel

def repairThenHalt : Config :=
  let holes : List Int := [-53,-3,0,2,8,11,18,55]
  let tape := (List.range 110).map (fun j => !(holes.contains (Int.ofNat j-53)))
  ⟨[], tape ++ selected121 5, .a, -53, 177⟩

set_option maxRecDepth 46000 in
set_option maxHeartbeats 0 in
theorem a_safe_D1_repair_can_precede_a_fatal_chain :
    let first := (run 150 repairThenHalt).getD repairThenHalt
    let ordinary := (run 153 repairThenHalt).getD repairThenHalt
    let beforeAgain := (run 1082 repairThenHalt).getD repairThenHalt
    let last := (run 1241 repairThenHalt).getD repairThenHalt
    run 150 repairThenHalt = some first ∧ first.state = .f ∧ first.head = 3 ∧
    first.right.headD false = true ∧
    run 153 repairThenHalt = some ordinary ∧ ordinary.state = .a ∧ ordinary.head = 6 ∧
    run 1082 repairThenHalt = some beforeAgain ∧ beforeAgain.state = .a ∧
    relHoles beforeAgain 0 13 = [0,2,5,8,11,12] ∧
    run 1241 repairThenHalt = some last ∧ last.state = .f ∧ last.head = 12 ∧
    step last = none := by decide +kernel

#print axioms oriented_seed_halts_after_first_merge
#print axioms same_recurrent_right_seed_allows_synthetic_left_halt
#print axioms a_safe_D1_repair_can_precede_a_fatal_chain

end Holdout696.PairedClocks
