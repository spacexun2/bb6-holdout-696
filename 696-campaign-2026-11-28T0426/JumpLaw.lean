import OrdinaryStencil

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.TripTransducer

private theorem ordinaryCostLength (xs : List Nat) :
    let atoms := xs.map Atom.ordinary
    rightTotal atoms + 6*xs.length = 3*(inTape atoms).length := by
  induction xs with
  | nil => decide
  | cons k xs ih =>
    change (3*k+3) + rightTotal (xs.map Atom.ordinary) + 6*(xs.length+1) =
      3*(input (.ordinary k) ++ inTape (xs.map Atom.ordinary)).length
    simp [input]
    omega

/-- The packed replay counts internal terminating zeros and physical
    distance to the B0 delimiter, recovering the exact raw step count. -/
theorem ordinaryDistanceCost (xs : List Nat) :
    let atoms := xs.map Atom.ordinary
    let distance := 1+(inTape atoms).length
    tripCost atoms + 1 + 6*xs.length = 4*distance := by
  dsimp [tripCost]
  rw [reverse_count]
  have h := ordinaryCostLength xs
  omega

/-- Three cells right of the fresh blank is the first atom's terminator
    exactly in its two-one case. This supplies the marker's XOR term. -/
theorem ordinaryMarkerBit (n : Nat) (rest : List Nat) :
    retBit (nextState ((n::rest).map Atom.ordinary)) =
      !((inTape ((n::rest).map Atom.ordinary)).getD 2 false) := by
  change retBit (retState (.ordinary n)) =
    !((input (.ordinary n) ++ inTape (rest.map Atom.ordinary)).getD 2 false)
  cases n with
  | zero => rfl
  | succ n => simp [retBit,retState,input,List.replicate_succ]

#print axioms ordinaryDistanceCost
#print axioms ordinaryMarkerBit
#print axioms ordinary_raw_stencil

end Holdout696.PairedClocks
