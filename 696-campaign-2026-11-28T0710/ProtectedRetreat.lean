import SixPassInverse

namespace Holdout696.PairedClocks

open BandExtension

def projectThrough (path : List Nat) (width word : Nat) : Nat × Nat :=
  path.foldl (fun (depth, w) r =>
    (depth-r, lowMask (depth-r) (transferWord r w))) (width, word)

/-- The second cut is at old physical -7, the 14th coefficient in the
right-anchored word at source age six. All subsequent left cuts are
strictly beyond the protected prefix. -/
theorem earlyForcedCutData :
    stages[6]?.map CohortStage.rightEnd = some 32 ∧
    (stages.take 6 |>.map CohortStage.retreat) = [0,0,0,1,0,0] ∧
    (35 : Int)-3*((0x1cb : Nat).log2 : Int) = 11 ∧
    (11 : Int)-3*6 = -7 ∧
    projectThrough ((stages.take 6).map CohortStage.retreat) 15 0x1cb = (14,0x3449) ∧
    projectThrough ((stages.drop 6).map CohortStage.retreat) 14 (0x3449 ^^^ (1 <<< 13)) =
        (4,0xb) ∧
    lowMask 2 (transferWord 2 0xb) = 3 := by decide +kernel

theorem lowMaskAgrees (n w : Nat) : sameBelow n (lowMask n w) w := by
  intro i hi
  rw [lowMask,Nat.shiftLeft_eq]
  simp [Nat.testBit_mod_two_pow,hi]

/-- The current approximation may discard all coefficients above the
protected width, and a side edit may change any of those coefficients.
The conclusion covers a side edit immediately before the last observed
wall as well. -/
inductive ProtectedPath : List Nat → Nat → Nat → Nat → Prop
  | nil {width word final} (edit : sameBelow width final word) :
      ProtectedPath [] width word final
  | cons {r path width word edited final} (edit : sameBelow width edited word)
      (later : ProtectedPath path (width-r) (transferWord r edited) final) :
      ProtectedPath (r::path) width word final

theorem projectedPath {path width init model final}
    (valid : ProtectedPath path width init final)
    (known : sameBelow width init model) :
    let out := projectThrough path width model
    sameBelow out.1 final out.2 := by
  induction valid generalizing model with
  | nil edit =>
    exact fun j h => (edit j h).trans (known j h)
  | @cons r rest n w e f edit later ih =>
    have agree : sameBelow n e model := fun j h => (edit j h).trans (known j h)
    have step := transferRestrictsPrefix agree r
    have trimmed := lowMaskAgrees (n-r) (transferWord r model)
    have h : sameBelow (n-r) (transferWord r e) (lowMask (n-r) (transferWord r model)) :=
      fun j b => (step j b).trans (trimmed j b).symm
    exact ih h

theorem sixPassesPreserveDoubleTail {word final : Nat}
    (tail : sameBelow 2 word 3)
    (guard : ProtectedPath (List.replicate 6 0) 2 word final) :
    sameBelow 2 final 3 := by
  have computed : projectThrough (List.replicate 6 0) 2 3 = (2,3) := by decide +kernel
  have proof := projectedPath guard tail
  rw [computed] at proof
  exact proof

/-- A proved modeled six-pass counterexample would force the regular
predecessor's first extra retreat to be one. The protected two columns
give two consecutive right-end holes and contradict this local condition. -/
theorem soleHistoryBlockedByProtectedPredecessor {history : RetreatHistory} {word final : Nat}
    (exactHistory : history=solePath)
    (oneRequired : (6,1) ∈ history → final.testBit 1 = false)
    (tail : sameBelow 2 word 3)
    (guard : ProtectedPath (List.replicate 6 0) 2 word final) :
    False := by
  have h : (6,1) ∈ history := by rw [exactHistory,solePath]; simp
  have yes := sixPassesPreserveDoubleTail tail guard 1 (by decide)
  have no := oneRequired h
  have computed : (3:Nat).testBit 1 = true := by decide
  rw [no,computed] at yes
  contradiction

#print axioms earlyForcedCutData
#print axioms projectedPath
#print axioms soleHistoryBlockedByProtectedPredecessor

end Holdout696.PairedClocks
