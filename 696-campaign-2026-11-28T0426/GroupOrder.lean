import FrontierRank

namespace Holdout696.PairedClocks

def separation (previous : Option Nat) (next : Nat) : Nat :=
  if previous = some next then 0 else 1

def residueRuns (previous : Option Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => separation previous p + residueRuns (some p) rest

private theorem triangle (previous : Option Nat) (p q : Nat) :
    separation previous q ≤ separation previous p + separation (some p) q := by
  unfold separation
  by_cases same : p = q
  · simp [same]
  · simp [same]
    split <;> omega

private theorem insertingLabel (previous : Option Nat) (p : Nat) (tail : List Nat) :
    residueRuns previous tail ≤ separation previous p + residueRuns (some p) tail := by
  cases tail with
  | nil => simp [residueRuns]
  | cons q rest =>
    have h := triangle previous p q
    simp only [residueRuns]
    omega

private theorem sameCopies (p n : Nat) (tail : List Nat) :
    residueRuns (some p) (List.replicate n p ++ tail) = residueRuns (some p) tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,residueRuns,separation,ih]

/-- The output labels are assigned in order to old holes. Each old hole
    may contribute no labels or any number of copies of its own label. -/
inductive OrderedCopies : List Nat → List Nat → Prop
  | empty : OrderedCopies [] []
  | erase {p xs ys} : OrderedCopies xs ys → OrderedCopies (p::xs) ys
  | keep {p xs ys} (extra : Nat) : OrderedCopies xs ys →
      OrderedCopies (p::xs) (List.replicate (extra+1) p ++ ys)

theorem orderedCopiesReduceRuns {before after : List Nat} (h : OrderedCopies before after) :
    ∀ previous, residueRuns previous after ≤ residueRuns previous before := by
  induction h with
  | empty => simp [residueRuns]
  | @erase p xs ys _ ih =>
    intro previous
    have bound := ih (some p)
    have front := insertingLabel previous p ys
    simp only [residueRuns]
    omega
  | @keep p xs ys extra _ ih =>
    intro previous
    have bound := ih (some p)
    simp only [List.replicate_succ,List.cons_append,residueRuns,sameCopies]
    omega

/-- A whole intervening run with labels distinct from both neighbors is
    lost before any further ordered deletions or repetitions. -/
theorem erasingWholeRunStrict (stem tail : List Nat) (previous : Option Nat)
    (a discarded b k : Nat) (leftDifferent : a ≠ discarded) (rightDifferent : discarded ≠ b) :
    residueRuns previous (stem ++ a :: b :: tail) <
      residueRuns previous (stem ++ a :: (List.replicate (k+1) discarded ++ b :: tail)) := by
  induction stem generalizing previous with
  | nil =>
    simp only [List.nil_append,List.replicate_succ,List.cons_append,residueRuns,sameCopies]
    simp [separation,leftDifferent,rightDifferent]
    split <;> omega
  | cons p stem ih =>
    simp only [List.cons_append,residueRuns]
    have bound := ih (some p)
    omega

theorem terminalTokenLabels (previous m : Nat) :
    (previous+3*(m+1))%3 = previous%3 ∧
    (previous+2)%3 ≠ previous%3 ∧
    (previous+2)%3 ≠ (previous+3*(m+1)+1)%3 := by omega

#print axioms orderedCopiesReduceRuns
#print axioms erasingWholeRunStrict
#print axioms terminalTokenLabels

end Holdout696.PairedClocks
