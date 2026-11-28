import Oriented121
import Rule102Cyclic9

namespace Holdout696.Wide

/-- A private left tape with the observed late width-121 word attached at 45. -/
def gateSynthetic : Config :=
  let holes : List Int := [-82,-79,1,16,0,-3,-30,-33,-36,-39,-42,-45,-48,-51]
  let tape := (List.range 127).map fun (j : Nat) => !(holes.contains (Int.ofNat j-82))
  ⟨[], tape ++ selected121 0, .a, -82, 165⟩

def rawHoles (c : Config) (lo : Int) (len : Nat) : List Int :=
  (List.range len).filterMap fun (j : Nat) =>
    let p := lo+Int.ofNat j
    if c.right.getD (p-c.head).toNat false then none else some p

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem synthetic_clock_created :
    let old := gateSynthetic
    let new := (run 265 old).getD old
    run 265 old = some new ∧ new.state = .a ∧ new.head = -83 ∧
    rawHoles old (-82) 99 = [-82,-79,-51,-48,-45,-42,-39,-36,-33,-30,-3,0,1,16] ∧
    rawHoles new (-79) 96 = [-79,-54,-30,-6,16] ∧
    Rule102.cyclicPasses 7 (BitVec.ofNat 9 385) = Rule102.solid9 24 := by
  decide +kernel

set_option maxRecDepth 68000 in
set_option maxHeartbeats 0 in
theorem synthetic_all_y_cut :
    let old := gateSynthetic
    let target := (run 5127 old).getD old
    run 5127 old = some target ∧ target.head = -95 ∧ target.state = .a ∧
      rawHoles target (-79) 75 = -79 :: ((List.range 24).map fun (j : Nat) => -75 + 3*Int.ofNat j) ++ [-5] := by
  decide +kernel

set_option maxRecDepth 68000 in
set_option maxHeartbeats 0 in
theorem synthetic_merge_loses_orientation :
    let old := gateSynthetic
    let target := (run 5378 old).getD old
    run 5378 old = some target ∧ target.head = -98 ∧ target.state = .a ∧
      rawHoles target (-82) 81 = [-82,-2] := by
  decide +kernel

#print axioms synthetic_clock_created
#print axioms synthetic_all_y_cut
#print axioms synthetic_merge_loses_orientation

end Holdout696.Wide

