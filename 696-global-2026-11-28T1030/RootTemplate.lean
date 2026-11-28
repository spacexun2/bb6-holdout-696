import Lean

namespace Holdout696.Global

def template (clock i : Nat) : Bool := (i &&& clock) == 0

theorem templateHalves (clock i : Nat) :
    template clock i =
      (!(i%2 == 1 && clock%2 == 1) && template (clock/2) (i/2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [template, beq_iff_eq, Bool.and_eq_true]
  have rem := Nat.mod_lt (i &&& clock) (by decide : 0<2)
  have lsb := Nat.and_mod_two_eq_one (a:=i) (b:=clock)
  have br : (!(i%2 == 1 && clock%2 == 1)) = true ↔
      ¬ (i%2=1 ∧ clock%2=1) := by simp <;> omega
  rw [← Nat.and_div_two]
  rw [br]
  omega

theorem templateEvenEven (c n : Nat) : template (2*c) (2*n) = template c n := by
  rw [templateHalves]
  have h₁ : (2*c)/2=c := by omega
  have h₂ : (2*n)/2=n := by omega
  have h₃ : (2*n)%2=0 := by omega
  simp [h₁,h₂,h₃]

theorem templateEvenOdd (c n : Nat) : template (2*c) (2*n+1) = template c n := by
  rw [templateHalves]
  have h₁ : (2*c)/2=c := by omega
  have h₂ : (2*n+1)/2=n := by omega
  have h₃ : (2*c)%2=0 := by omega
  simp [h₁,h₂,h₃]

theorem templateOddEven (c n : Nat) : template (2*c+1) (2*n) = template c n := by
  rw [templateHalves]
  have h₁ : (2*c+1)/2=c := by omega
  have h₂ : (2*n)/2=n := by omega
  have h₃ : (2*n)%2=0 := by omega
  simp [h₁,h₂,h₃]

theorem templateOddOdd (c n : Nat) : template (2*c+1) (2*n+1) = false := by
  rw [templateHalves]
  have h₁ : (2*c+1)%2=1 := by omega
  have h₂ : (2*n+1)%2=1 := by omega
  simp [h₁,h₂]

def sweep : (Nat → Bool) → Nat → Bool
  | word, 0 => word 0
  | word, i+1 => word (i+1) != word i

/-- One multiplication by U=1+X drops the template's clock by one.
This derives the negative-power coefficient formula directly on streams. -/
theorem sweepTemplate (clock : Nat) (pos : 0<clock) (i : Nat) :
    sweep (template clock) i = template (clock-1) i := by
  induction clock using Nat.strongRecOn generalizing i with
  | ind clock ih =>
    have digits : ∃ c, clock=2*c+1 ∨ clock=2*(c+1) := by
      refine ⟨if clock%2=1 then clock/2 else clock/2-1,?_⟩
      split <;> omega
    have site : ∃ n, i=2*n ∨ i=2*n+1 := ⟨i/2,by omega⟩
    obtain ⟨c,odd|even⟩ := digits
    · subst clock
      have reduce : 2*c+1-1=2*c := by omega
      rw [reduce]
      obtain ⟨n,bit|bit⟩ := site
      · subst i
        cases n with
        | zero => simp [sweep,template]
        | succ k =>
          have index : 2*(k+1)=(2*k+1)+1 := by omega
          rw [index]
          change (template (2*c+1) (2*(k+1)) != template (2*c+1) (2*k+1)) =
              template (2*c) (2*(k+1))
          simp [templateOddEven,templateOddOdd,templateEvenEven]
      · subst i
        simp [sweep,templateOddOdd,templateOddEven,templateEvenOdd]
    · subst clock
      have reduce : 2*(c+1)-1=2*c+1 := by omega
      rw [reduce]
      obtain ⟨n,bit|bit⟩ := site
      · subst i
        cases n with
        | zero => simp [sweep,template]
        | succ k =>
          have index : 2*(k+1)=(2*k+1)+1 := by omega
          rw [index]
          change (template (2*(c+1)) (2*(k+1)) != template (2*(c+1)) (2*k+1)) =
              template (2*c+1) (2*(k+1))
          rw [templateEvenEven,templateEvenOdd,templateOddEven]
          have reduceSmall : c+1-1=c := by omega
          simpa [sweep,reduceSmall] using ih (c+1) (by omega) (by omega) (k+1)
      · subst i
        simp [sweep,templateEvenOdd,templateEvenEven,templateOddOdd]

def below (width : Nat) (a b : Nat → Bool) : Prop :=
  ∀ i, i<width → a i = b i

theorem propagate {w : Nat} {a b : Nat → Bool} (sig : below w a b) :
    below w (sweep a) (sweep b) := by
  intro i h
  cases i with
  | zero => exact sig 0 h
  | succ i => simp [sweep,sig (i+1) h,sig i (by omega)]

theorem cancelSweep {w : Nat} {a b : Nat → Bool} (sig : below w (sweep a) (sweep b)) :
    below w a b := by
  intro i
  induction i with
  | zero => exact sig 0
  | succ i ih =>
    intro h
    have last := ih (by omega)
    have next := sig (i+1) h
    simp only [sweep,last] at next
    cases b i <;> simpa using next

def swept : Nat → (Nat → Bool) → Nat → Bool
  | 0, word => word
  | n+1, word => swept n (sweep word)

theorem sweptCongr {w n : Nat} {a b : Nat → Bool} (agree : below w a b) :
    below w (swept n a) (swept n b) := by
  induction n generalizing a b with
  | zero => exact agree
  | succ _ ih => exact ih (propagate agree)

theorem templateFullySwept (clock : Nat) :
    swept clock (template clock) = fun _ => true := by
  induction clock with
  | zero => funext i; simp [swept,template]
  | succ n ih =>
    have one : sweep (template (n+1)) = template n := by
      funext i
      simpa using sweepTemplate (n+1) (by omega) i
    simpa [swept,one] using ih

theorem cancelSweeps {w n : Nat} {a b : Nat → Bool} (sig : below w (swept n a) (swept n b)) :
    below w a b := by
  induction n generalizing a b with
  | zero => exact sig
  | succ _ ih => exact cancelSweep (ih sig)

/-- A trace with arbitrary edits beyond the inspected prefix. The
unbounded length and the locations of all off-prefix edits are immaterial. -/
inductive Trace (w : Nat) : Nat → (Nat → Bool) → (Nat → Bool) → Prop
  | done {a z} (edit : below w z a) : Trace w 0 a z
  | pass {n a edited z} (edit : below w edited a)
      (tail : Trace w n (sweep edited) z) : Trace w (n+1) a z

theorem traceConserves {w n a z} (run : Trace w n a z) : below w z (swept n a) := by
  induction run with
  | done edit => exact edit
  | @pass n a edited z edit tail ih =>
    exact fun i h => (ih i h).trans (sweptCongr (n:=n) (propagate edit) i h)

theorem packedTraceForcesRoot {w clock a z} (run : Trace w clock a z)
    (packed : ∀ i, i<w → z i=true) : below w a (template clock) := by
  apply cancelSweeps (n:=clock)
  rw [templateFullySwept]
  exact fun i h => (traceConserves run i h).symm.trans (packed i h)

/-- If the first mismatch is below the lowest edited coefficient, the
next right cut's full run of consecutive right holes has exactly that length. -/
theorem firstMismatchIsNextRetreat {m clock a z} (run : Trace (m+1) clock a z)
    (agree : below m a (template clock)) (atMismatch : a m ≠ template clock m) :
    below m z (fun _ => true) ∧ z m=false := by
  have outward := sweptCongr (n:=clock) agree
  rw [templateFullySwept] at outward
  have old := traceConserves run
  have yes : below m z (fun _ => true) :=
    fun i h => (old i (by omega)).trans (outward i h)
  refine ⟨yes,?_⟩
  cases value : z m with
  | false => rfl
  | true =>
    have packed : ∀ i, i<m+1 → z i=true := by
      intro i hi
      by_cases hm : i<m
      · exact yes i hm
      · have eq : i=m := by omega
        simpa [eq] using value
    exact False.elim (atMismatch (packedTraceForcesRoot run packed m (by omega)))

#print axioms sweepTemplate
#print axioms templateFullySwept
#print axioms packedTraceForcesRoot
#print axioms firstMismatchIsNextRetreat

end Holdout696.Global
