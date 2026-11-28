import Progress

namespace Holdout696.PairedClocks

open Holdout696.TripTransducer

/-- A frame of `m` groups, including the group containing the sentinel,
    has `m-1` gap flags. The physical rightmost flag is the most significant. -/
def frontierRank (gaps : List Bool) : Nat :=
  2^(gaps.length+1)-1-cellsKey gaps

theorem frontierBounds (gaps : List Bool) :
    2^gaps.length ≤ frontierRank gaps ∧ frontierRank gaps < 2^(gaps.length+1) := by
  have key := keyBound gaps
  have positive : 0 < (2:Nat)^gaps.length := by exact Nat.two_pow_pos _
  unfold frontierRank
  rw [Nat.pow_succ]
  omega

theorem fewerGroupsReduce (a b : List Bool) (fewer : b.length < a.length) :
    frontierRank b < frontierRank a := by
  have size : (2:Nat)^(b.length+1) ≤ 2^a.length :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have ha := (frontierBounds a).1
  have hb := (frontierBounds b).2
  omega

theorem openedGapReduces (left written right : List Bool)
    (sameCount : left.length = written.length) :
    frontierRank (written ++ true :: right) < frontierRank (left ++ false :: right) := by
  have key := delimiterRaisesCroppedKey left written right 0 sameCount (by omega)
  simp only [List.drop_zero] at key
  have lower := (frontierBounds (left ++ false :: right)).1
  have length : (left ++ false :: right).length = (written ++ true :: right).length := by
    simp [sameCount]
  have pos : 0 < (2:Nat)^((left ++ false :: right).length) := Nat.two_pow_pos _
  unfold frontierRank at lower ⊢
  simp only [← length]
  omega

inductive FrontierMove : List Bool → List Bool → Prop
  | loses {a b} : b.length < a.length → FrontierMove a b
  | opens (left written right : List Bool) : left.length = written.length →
      FrontierMove (left ++ false :: right) (written ++ true :: right)

theorem frontierMoveReduces {a b : List Bool} (move : FrontierMove a b) :
    frontierRank b < frontierRank a := by
  cases move with
  | loses fewer => exact fewerGroupsReduce _ _ fewer
  | opens l w r h => exact openedGapReduces l w r h

inductive FrontierWalk : Nat → List Bool → List Bool → Prop
  | empty (a) : FrontierWalk 0 a a
  | step {n a b c} : FrontierWalk n a b → FrontierMove b c →
      FrontierWalk (n+1) a c

theorem frontierWalkCost {n : Nat} {a b : List Bool} (walk : FrontierWalk n a b) :
    n + frontierRank b ≤ frontierRank a := by
  induction walk with
  | empty => simp
  | step _ move ih => have less := frontierMoveReduces move; omega

theorem frontierWalkBudget {n : Nat} {a b : List Bool} (walk : FrontierWalk n a b) :
    n ≤ 2^(a.length+1)-2 := by
  have used := frontierWalkCost walk
  have left : (1:Nat) ≤ 2^b.length := Nat.two_pow_pos _
  have reserve := (frontierBounds b).1
  have cap := (frontierBounds a).2
  omega

/- The raw atom certificate supplies the crucial support rule used in the
   group assignment. Each nonempty cluster writes at most its final cell. -/
theorem packedTokensPaint (m : Nat) (rest : List Atom) :
    paint (List.replicate (m+1) .token ++ rest) =
      List.replicate (3*m) true ++ [true,true,!retBit (nextState rest)] ++ paint rest := by
  induction m with
  | zero => simp [paint,output]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, paint,ih]
    have next : nextState (List.replicate (m+1) .token ++ rest) = .e := by
      simp [List.replicate_succ,nextState,retState]
    rw [next]
    simp only [output,retBit]
    have three : 3*(m+1) = 3*m+3 := by omega
    rw [three]
    rfl

#print axioms frontierMoveReduces
#print axioms frontierWalkBudget
#print axioms packedTokensPaint

end Holdout696.PairedClocks
