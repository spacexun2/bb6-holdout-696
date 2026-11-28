import RightCycle

namespace Holdout696.PairedClocks

open Holdout696

def inExterior (late : Bool) (p : Nat) : Bool :=
  (p = (if late then 155 else 101)) ||
    (92 ≤ p && p ≤ 254 && (p-92)%6 = 0)

def inFarTurns (p : Nat) : Bool := 356 ≤ p && (p-356)%43 ≤ 1

def markerWitness (late : Bool) : Config :=
  let cells := (List.range 788).map (fun p =>
    !([0,5,51,52,82,85].contains p || inExterior late p || inFarTurns p))
  ⟨[],cells,.a,0,787⟩

def holesBetween (row : Config) (start : Int) (width : Nat) : List Int :=
  ((List.range width).map (fun j => start+Int.ofNat j)).filter (fun p =>
    !row.right.getD (p-row.head).toNat false)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem two_passes_expose_distinct_replacements :
    let first := (run 2669 (markerWitness false)).getD (markerWitness false)
    let second := (run 2669 (markerWitness true)).getD (markerWitness true)
    let afterFirst := (run 2978 (markerWitness false)).getD (markerWitness false)
    let afterSecond := (run 2978 (markerWitness true)).getD (markerWitness true)
    run 2669 (markerWitness false) = some first ∧
    run 2669 (markerWitness true) = some second ∧
    first.head = -5 ∧ second.head = -5 ∧ first.state = .a ∧ second.state = .a ∧
    holesBetween first 74 13 = [76,79,82,85,86] ∧
    holesBetween second 74 13 = [76,79,82,85,86] ∧
    run 2978 (markerWitness false) = some afterFirst ∧
    run 2978 (markerWitness true) = some afterSecond ∧
    afterFirst.head = -6 ∧ afterSecond.head = -6 ∧
    holesBetween afterFirst 73 77 = [73,95,101] ∧
    holesBetween afterSecond 73 77 = [73,149] := by decide +kernel

#print axioms two_passes_expose_distinct_replacements

end Holdout696.PairedClocks
