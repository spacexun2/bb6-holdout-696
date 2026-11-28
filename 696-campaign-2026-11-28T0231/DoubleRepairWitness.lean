import Oriented121

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.Wide

def twoRepairs : Config :=
  let holes : List Int := [-81,-3,0,2,8,11,17,23,51,109]
  let leftWord := (List.range 192).map (fun j => !(holes.contains (Int.ofNat j-81)))
  ⟨[], leftWord ++ selected121 5, .a, -81, 231⟩

def visits (steps : Nat) (state : State) (head : Int) : Bool :=
  match run steps twoRepairs with
  | none => false
  | some c => decide (c.state = state ∧ c.head = head)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem two_safe_repairs_can_precede_F0 :
    visits 234 .f 3 = true ∧ visits 237 .a 6 = true ∧
    visits 1942 .f 9 = true ∧ visits 1945 .a 12 = true ∧
    visits 8233 .f 24 = true ∧ run 8234 twoRepairs = none := by
  decide +kernel

#print axioms two_safe_repairs_can_precede_F0

end Holdout696.PairedClocks
