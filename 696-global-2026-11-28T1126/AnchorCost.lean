import TripTransducer

namespace Holdout696.AnchorTrips

open Holdout696.TripTransducer

private theorem costLength (atoms : List Atom) :
    rightTotal atoms + 6*atoms.length = 3*(inTape atoms).length := by
  induction atoms with
  | nil => decide
  | cons a rest ih =>
    cases a <;>
      simp [rightTotal,inTape,input,rightCost] at ih ⊢ <;> omega

/-- A delimiter at distance L costs 4L-1-6(k+t). Ordinary atoms and
    safe tokens partition the successfully parsed list of atoms. -/
theorem distanceCostWithTokens (atoms : List Atom) :
    tripCost atoms = 4*(1+(inTape atoms).length)-1-6*atoms.length := by
  unfold tripCost
  rw [reverse_count]
  have exactCost := costLength atoms
  omega

#print axioms distanceCostWithTokens

end Holdout696.AnchorTrips
