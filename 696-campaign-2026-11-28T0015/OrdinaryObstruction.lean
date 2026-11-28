import TripTransducer

namespace Holdout696
namespace TripTransducer

def shortAtom : Atom := .ordinary 0
def threeRun : Atom := .ordinary 1
def fourRun : Atom := .ordinary 2
def fiveRun : Atom := .ordinary 3

def wordPower (word : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => word ++ wordPower word n

def ones : List Bool := [true, true, true]
def shortWord : List Bool := [true, true, false]
def tokenWord : List Bool := [true, false, true]
def trigger : List Bool := [true, false]

theorem bridge (n : Nat) :
    trigger ++ wordPower shortWord n = wordPower tokenWord n ++ trigger := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      trigger ++ wordPower shortWord (n+1) =
          tokenWord ++ (trigger ++ wordPower shortWord n) := by rfl
      _ = wordPower tokenWord (n+1) ++ trigger := by simp [ih, wordPower, List.append_assoc]

theorem paint_five (k : Nat) (rest : List Atom) :
    paint (List.replicate k fiveRun ++ threeRun :: rest) =
      wordPower shortWord (2*k) ++ paint (threeRun :: rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstate : nextState (List.replicate k fiveRun ++ threeRun :: rest) = .e := by
      cases k <;> rfl
    have hcount : 2 * (k+1) = 2*k+1+1 := by omega
    rw [List.replicate_succ, List.cons_append, paint, hstate, ih, hcount]
    simp [wordPower, output, fiveRun, shortWord, retBit]

theorem paint_four (k : Nat) (rest : List Atom) :
    paint (fourRun :: (List.replicate k fiveRun ++ threeRun :: rest)) =
      trigger ++ wordPower shortWord (2*k+1) ++ paint (threeRun :: rest) := by
  have hstate : nextState (List.replicate k fiveRun ++ threeRun :: rest) = .e := by
    cases k <;> rfl
  simp only [paint, hstate, output, fourRun, retBit]
  rw [paint_five]
  rfl

theorem paint_shorts (m : Nat) (rest : List Atom) :
    paint (List.replicate (m+1) shortAtom ++ fourRun :: rest) =
      List.replicate (3*m+2) true ++ false :: paint (fourRun :: rest) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, paint, ih]
    have hc : 3 * (m+1)+2 = 3*m+2+1+1+1 := by omega
    rw [hc]
    rfl

theorem inTape_tokens (n : Nat) :
    inTape (List.replicate n .token) = wordPower tokenWord n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tokenWord ++ inTape (List.replicate n .token) = tokenWord ++ wordPower tokenWord n
    rw [ih]

def source (m k : Nat) (rest : List Atom) : List Atom :=
  List.replicate (m+1) shortAtom ++ (fourRun :: (List.replicate k fiveRun ++ threeRun :: rest))

def nextAtoms (m k : Nat) : List Atom :=
  .ordinary (3*m+1) :: List.replicate (2*k+1) .token

def remainder (rest : List Atom) (tail : List Bool) : List Bool :=
  true :: true :: retBit (nextState rest) :: paint rest ++ true :: tail

theorem exposed (m k : Nat) (rest : List Atom) (tail : List Bool) :
    retBit (nextState (source m k rest)) :: (paint (source m k rest) ++ true :: tail) =
      inTape (nextAtoms m k) ++ true :: false :: false :: remainder rest tail := by
  unfold source
  rw [paint_shorts, paint_four]
  simp only [List.replicate_succ, List.cons_append, nextState, retState, shortAtom, retBit]
  have hthree : paint (threeRun :: rest) = false :: true :: true :: retBit (nextState rest) :: paint rest := by rfl
  rw [hthree, bridge]
  change _ = (input (.ordinary (3*m+1)) ++ inTape (List.replicate (2*k+1) .token)) ++ _
  rw [inTape_tokens]
  simp [input, trigger, remainder, List.replicate_succ, List.append_assoc]

/-- Ordinary trips are not a forward-closed safety hypothesis.
    The parameters allow arbitrarily long left padding and token chains. -/
theorem two_trip_obstruction (m k : Nat) (rest : List Atom) (tail : List Bool) (h r : Int) :
    ∃ c, run (tripCost (source m k rest) + (1 + (rightTotal (nextAtoms m k) + 2)))
      (atHead .a h r [] (false :: (inTape (source m k rest) ++ false :: tail))) = some c ∧
      c.state = .f ∧ c.right.headD false = false ∧ step c = none := by
  rw [run_add, run_trip, pop_view, Option.bind_some]
  have ew := exposed m k rest tail
  rw [ew]
  change ∃ c, run (1 + (rightTotal (nextAtoms m k) + 2))
      (atHead .a (h-1) _ [] (false :: (inTape (nextAtoms m k) ++ true :: false :: false :: remainder rest tail))) =
        some c ∧ c.state = .f ∧ c.right.headD false = false ∧ step c = none
  obtain ⟨c, hc, hf, _, hr⟩ := read_f_after_atoms (nextAtoms m k) [] (false :: remainder rest tail) (h-1) _
  exact ⟨c, hc, hf, by simp [hr], by simp [step, hf, hr, rule]⟩

#print axioms two_trip_obstruction

end TripTransducer
end Holdout696
