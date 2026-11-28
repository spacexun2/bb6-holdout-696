import TripTransducer

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.TripTransducer

def deepAtoms (extra : Nat) (rest : List Atom) : List Atom := .ordinary extra :: rest

def nextHead (extra : Nat) (h : Int) : Int := h-1-(if extra=0 then 0 else 1)

def extraCost (extra : Nat) : Nat := if extra=0 then 0 else 3

def leadingOnes (extra : Nat) : List Bool := if extra=0 then [true] else [true,true]

/-- If the first atom is ordinary, the normalized A marker moves one cell for
    its two-one case or two cells otherwise, while all painted atoms remain. -/
theorem normalizeLeading (extra : Nat) (rest : List Atom) (tail : List Bool) (h r : Int) :
    let atoms := deepAtoms extra rest
    let mark := max r (h+1+(inTape atoms).length)
    let painted := paint atoms ++ true :: tail
    run (tripCost atoms + extraCost extra)
      (atHead .a h r [] (false :: (inTape atoms ++ false :: tail))) =
      some (atHead .a (nextHead extra h) mark [] (false :: (leadingOnes extra ++ painted))) := by
  dsimp only
  rw [run_add,run_trip,pop_view]
  cases extra with
  | zero => simp [extraCost,deepAtoms,nextState,retState,retBit,nextHead,leadingOnes,leftInput,run]
  | succ extra =>
    simp only [extraCost,Nat.succ_ne_zero,ite_false,Option.bind_some,deepAtoms,nextState,
      retState,retBit]
    let atoms := deepAtoms (extra+1) rest
    let painted := paint atoms ++ true :: tail
    let mark := max r (h+1+(inTape atoms).length)
    change run 3 (atHead .a (h-1) mark [] (false :: false :: painted)) =
      some (atHead .a (nextHead (extra+1) h) mark [] (false :: (leadingOnes (extra+1) ++ painted)))
    rw [blip]
    have hr : max mark (h-1+1) = mark := by
      apply Int.max_eq_left
      dsimp [mark]
      exact Int.le_trans (by omega) (Int.le_max_right r (h+1+(inTape atoms).length))
    rw [hr]
    simp [leftInput,nextHead,leadingOnes]

theorem markerDistance (h p : Int) (growth extra : Nat) :
    (p+growth)-nextHead extra h =
      (p-h)+growth+1+(if extra=0 then 0 else 1) := by
  unfold nextHead
  split <;> omega

#print axioms normalizeLeading
#print axioms markerDistance

end Holdout696.PairedClocks
