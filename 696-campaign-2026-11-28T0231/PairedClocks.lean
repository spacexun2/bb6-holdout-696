import Rule102Cyclic9

namespace Holdout696.PairedClocks

open Rule102

structure Epoch where
  outerLeft : Nat
  shared : Nat
  outerRight : Nat
  spanLeft : Nat
  spanRight : Nat
  signatureLeft : BitVec 9
  signatureRight : BitVec 9

def advance (p : Epoch) (n : Nat) : Epoch :=
  ⟨p.outerLeft-n, p.shared-n, p.outerRight-n,
   p.spanLeft+n, p.spanRight+n,
   cyclicPasses n p.signatureLeft, cyclicPasses n p.signatureRight⟩

def through (p : Epoch) (n : Nat) : Prop :=
  n ≤ p.outerLeft ∧ n ≤ p.shared ∧ n ≤ p.outerRight

inductive Wall where
  | left | center | right
  deriving DecidableEq

def winner (p : Epoch) : Wall :=
  if p.outerLeft ≤ p.shared ∧ p.outerLeft ≤ p.outerRight then .left
  else if p.shared ≤ p.outerRight then .center
  else .right

def age (p : Epoch) : Nat := min p.outerLeft (min p.shared p.outerRight)

theorem unchanged_winner {p : Epoch} {n : Nat} (h : through p n) :
    winner (advance p n) = winner p := by
  rcases h with ⟨hl,hc,hr⟩
  have h1 : p.outerLeft-n ≤ p.shared-n ↔ p.outerLeft ≤ p.shared := by omega
  have h2 : p.outerLeft-n ≤ p.outerRight-n ↔ p.outerLeft ≤ p.outerRight := by omega
  have h3 : p.shared-n ≤ p.outerRight-n ↔ p.shared ≤ p.outerRight := by omega
  simp only [winner, advance, h1,h2,h3]

theorem center_wins_iff (p : Epoch) :
    winner p = .center ↔ p.shared < p.outerLeft ∧ p.shared ≤ p.outerRight := by
  unfold winner
  split <;> rename_i h
  · simp only [reduceCtorEq, false_iff, not_and]
    omega
  · split <;> rename_i h2
    · simp only [true_iff]
      omega
    · simp only [reduceCtorEq, false_iff, not_and]
      omega

theorem right_wins_iff (p : Epoch) :
    winner p = .right ↔ p.outerRight < p.outerLeft ∧ p.outerRight < p.shared := by
  unfold winner
  split <;> rename_i h
  · simp only [reduceCtorEq, false_iff, not_and]
    omega
  · split <;> rename_i h2
    · simp only [reduceCtorEq, false_iff, not_and]
      omega
    · simp only [true_iff]
      omega

theorem left_wins_iff (p : Epoch) :
    winner p = .left ↔ p.outerLeft ≤ p.shared ∧ p.outerLeft ≤ p.outerRight := by
  unfold winner
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

/-- A signature match is a necessary filter for packing at the first wall. -/
def centerMatch (p : Epoch) : Prop :=
  p.outerLeft = p.shared+1 ∧ p.shared ≤ p.outerRight ∧
    ¬ projectedMismatch p.shared p.spanLeft p.signatureLeft

def rightMatch (p : Epoch) : Prop :=
  p.shared = p.outerRight+1 ∧ p.outerRight < p.outerLeft ∧
    ¬ projectedMismatch p.outerRight p.spanRight p.signatureRight

theorem mismatch_across (t n span : Nat) (signature : BitVec 9) (h : n ≤ t) :
    projectedMismatch t span signature ↔
      projectedMismatch (t-n) (span+n) (cyclicPasses n signature) := by
  have hc : n+(t-n)=t := by omega
  have hs : span+n+(t-n)=span+t := by omega
  unfold projectedMismatch
  rw [← cyclic_add, hc, hs]

theorem joint_match_invariant {p : Epoch} {n : Nat} (h : through p n) :
    (centerMatch (advance p n) ↔ centerMatch p) ∧
    (rightMatch (advance p n) ↔ rightMatch p) := by
  rcases h with ⟨hl,hc,hr⟩
  have h1 : p.outerLeft-n = p.shared-n+1 ↔ p.outerLeft = p.shared+1 := by omega
  have h2 : p.shared-n ≤ p.outerRight-n ↔ p.shared ≤ p.outerRight := by omega
  have h3 : p.shared-n = p.outerRight-n+1 ↔ p.shared = p.outerRight+1 := by omega
  have h4 : p.outerRight-n < p.outerLeft-n ↔ p.outerRight < p.outerLeft := by omega
  simp only [centerMatch,rightMatch,advance,h1,h2,h3,h4,
    ← mismatch_across _ n _ _ hc, ← mismatch_across _ n _ _ hr, iff_self, and_self]

structure ResetInput where
  outerLeft : Nat
  outerRight : Nat
  retreat : Nat
  nextSpacing : Nat
  spanLeft : Nat
  spanRight : Nat
  signatureLeft : BitVec 9
  signatureRight : BitVec 9

def backRotate9 (count : Nat) (word : BitVec 9) : BitVec 9 :=
  let shift := count % 9
  (word >>> shift) ||| (word <<< (9-shift))

def monomial9 (exp : Nat) : BitVec 9 := BitVec.ofNat 9 (1 <<< (exp%9))

def afterCenterCut (p : ResetInput) : Epoch :=
  ⟨p.outerLeft-1, p.retreat+p.nextSpacing, p.outerRight,
   p.spanLeft+1-p.retreat, p.spanRight-p.nextSpacing,
   backRotate9 p.retreat (cyclicSweep p.signatureLeft ^^^ 1),
   p.signatureRight ^^^ monomial9 (p.spanRight-1)⟩

theorem left_candidate_clocks (p : ResetInput) :
    centerMatch (afterCenterCut p) →
    p.outerLeft = p.retreat+p.nextSpacing+2 ∧ p.retreat+p.nextSpacing ≤ p.outerRight := by
  intro h
  have h1 := h.1
  have h2 := h.2.1
  simp only [afterCenterCut] at h1 h2
  exact ⟨by omega,h2⟩

theorem right_candidate_clocks (p : ResetInput) :
    rightMatch (afterCenterCut p) →
    p.retreat+p.nextSpacing = p.outerRight+1 ∧ p.outerRight+2 ≤ p.outerLeft := by
  intro h
  have h1 := h.1
  have h2 := h.2.1
  simp only [afterCenterCut] at h1 h2
  exact ⟨h1,by omega⟩

/-- Replacing the outer-right marker in the same lane changes only the right
    clock formula. The other clocks pay for the right cut as a full crossing. -/
def afterRightFirst (p : Epoch) (retreat spacing : Nat) : Epoch :=
  let afterPasses := advance p p.outerRight
  ⟨afterPasses.outerLeft-1, afterPasses.shared-1, retreat+spacing,
   afterPasses.spanLeft+1, afterPasses.spanRight+1-retreat,
   cyclicSweep afterPasses.signatureLeft,
   backRotate9 retreat (cyclicSweep afterPasses.signatureRight ^^^ 1)⟩

theorem right_repeat_arithmetic (p : Epoch) (u w : Nat)
    (before : winner p = .right)
    (after : rightMatch (afterRightFirst p u w)) :
    u+w = p.shared-p.outerRight-2 ∧ p.shared ≤ p.outerLeft := by
  have rightWins := (right_wins_iff p).mp before
  have h1 := after.1
  have h2 := after.2.1
  simp only [afterRightFirst,advance] at h1 h2
  omega

theorem right_repeat_middle_untied (p : Epoch) (u w : Nat)
    (hw : winner p = .right)
    (hm : rightMatch (afterRightFirst p u w)) :
    u+w + p.outerRight + 2 = p.shared ∧
    ((afterRightFirst p u w).outerLeft-(u+w+1) > 0 ↔ p.outerLeft > p.shared) := by
  rcases right_repeat_arithmetic p u w hw hm with ⟨h, _⟩
  have h1 := hm.1
  simp only [afterRightFirst,advance] at h1 ⊢
  omega

def leftForecast (p : Epoch) : Prop :=
  p.outerLeft = p.shared+1 ∧ ¬ projectedMismatch p.shared p.spanLeft p.signatureLeft

def rightForecast (p : Epoch) : Prop :=
  p.shared = p.outerRight+1 ∧ ¬ projectedMismatch p.outerRight p.spanRight p.signatureRight

theorem keepLeftForecastAfterRightFirst (p : Epoch) (u w : Nat)
    (h : winner p = .right) :
    leftForecast (afterRightFirst p u w) ↔ leftForecast p := by
  rcases (right_wins_iff p).mp h with ⟨hl,hc⟩
  have h1 : p.shared-p.outerRight-1=p.shared-(p.outerRight+1) := by omega
  have h2 : p.outerLeft-p.outerRight-1=p.outerLeft-(p.outerRight+1) := by omega
  have h3 : p.outerLeft-(p.outerRight+1) = p.shared-(p.outerRight+1)+1 ↔
      p.outerLeft=p.shared+1 := by omega
  have hp : cyclicPasses (p.outerRight+1) p.signatureLeft =
      cyclicSweep (cyclicPasses p.outerRight p.signatureLeft) := by
    rw [cyclic_add]
    rfl
  have h4 : p.spanLeft+p.outerRight+1=p.spanLeft+(p.outerRight+1) := by omega
  simp only [leftForecast,afterRightFirst,advance,h1,h2,h3,h4,← hp,
    ← mismatch_across _ (p.outerRight+1) _ _ hc]

/-- A left-wall cut can touch the left end of L while preserving L's rightmost
    hole. The individual forecast for R therefore keeps its two live clocks. -/
def afterLeftFirst (p : Epoch) (newLeft span : Nat) (signature : BitVec 9) : Epoch :=
  let afterPasses := advance p p.outerLeft
  ⟨newLeft,afterPasses.shared,afterPasses.outerRight,span,afterPasses.spanRight,
   signature,afterPasses.signatureRight⟩

theorem keepRightForecastAfterLeftFirst (p : Epoch) (newLeft span : Nat) (s : BitVec 9)
    (h : winner p = .left) :
    rightForecast (afterLeftFirst p newLeft span s) ↔ rightForecast p := by
  rcases (left_wins_iff p).mp h with ⟨hc,hr⟩
  have h1 : p.shared-p.outerLeft = p.outerRight-p.outerLeft+1 ↔
      p.shared=p.outerRight+1 := by omega
  simp only [rightForecast,afterLeftFirst,advance,h1,← mismatch_across _ p.outerLeft _ _ hr]

#print axioms unchanged_winner
#print axioms joint_match_invariant
#print axioms left_candidate_clocks
#print axioms right_candidate_clocks
#print axioms right_repeat_arithmetic
#print axioms right_repeat_middle_untied
#print axioms keepLeftForecastAfterRightFirst
#print axioms keepRightForecastAfterLeftFirst

end Holdout696.PairedClocks
