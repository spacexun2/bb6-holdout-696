import RightCycle

namespace Holdout696
namespace TripTransducer

/-- Whole atoms read by the right sweep in state B. -/
inductive Atom where
  | ordinary (extra : Nat)
  | token
  deriving DecidableEq, Repr

def input : Atom → List Bool
  | .ordinary extra => true :: true :: List.replicate extra true ++ [false]
  | .token => [true, false, true]

/-- The part of the left zipper pushed by the right sweep, in reverse order. -/
def pushed : Atom → List Bool
  | .ordinary extra => true :: true :: false :: List.replicate extra false
  | .token => [false, false, false]

def rightCost : Atom → Nat
  | .ordinary extra => 3 * extra + 3
  | .token => 3

def retState : Atom → State
  | .ordinary 0 => .c
  | _ => .e

def retBit (q : State) : Bool := q == .c

/-- The rewritten atom in physical left-to-right order. -/
def output (q : State) : Atom → List Bool
  | .ordinary 0 => [true, true, retBit q]
  | .ordinary (k + 1) => List.replicate k true ++ [false, true, true, retBit q]
  | .token => [true, true, !(retBit q)]

def atHead (q : State) (h r : Int) (l w : List Bool) : Config := ⟨l, w, q, h, r⟩

theorem ordinary_one (l w : List Bool) (h r : Int) (k : Nat) :
    run 3 (atHead .b h r l (input (.ordinary (k+1)) ++ w)) =
    some (atHead .b (h+1) (max r (h+2)) (false :: l) (input (.ordinary k) ++ w)) := by
  simp [atHead, input, List.replicate_succ, run, step, rule, Int.add_assoc]
  congr 1 <;> omega

theorem run_atom (a : Atom) (l w : List Bool) (h r : Int) :
    run (rightCost a) (atHead .b h r l (input a ++ w)) =
    some (atHead .b (h + (input a).length) (max r (h + (input a).length)) (pushed a ++ l) w) := by
  cases a with
  | token =>
    simp [rightCost, atHead, input, pushed, run, step, rule, Int.add_assoc]
    congr 1 <;> omega
  | ordinary k =>
    induction k generalizing l h r with
    | zero =>
      simp [rightCost, atHead, input, pushed, run, step, rule, Int.add_assoc]
      congr 1 <;> omega
    | succ k ih =>
      have hc : rightCost (.ordinary (k+1)) = 3 + rightCost (.ordinary k) := by
        simp [rightCost]; omega
      rw [hc, run_add, ordinary_one]
      simp only [Option.bind_some]
      rw [ih]
      simp only [input, pushed, List.length_cons, List.length_append,
        List.length_replicate, List.length_nil, Nat.zero_add, List.cons_append]
      congr 1
      · simp only [atHead]
        congr 1
        all_goals first | omega | (rw [List.replicate_succ']; simp)

def inTape (atoms : List Atom) : List Bool := atoms.flatMap input

def rightTotal (atoms : List Atom) : Nat := (atoms.map rightCost).sum

def leftStack (atoms : List Atom) : List Bool := atoms.reverse.flatMap pushed

theorem run_atoms (atoms : List Atom) (l w : List Bool) (h r : Int) :
    run (rightTotal atoms) (atHead .b h r l (inTape atoms ++ w)) =
    some (atHead .b (h + (inTape atoms).length)
      (if atoms.isEmpty then r else max r (h + (inTape atoms).length)) (leftStack atoms ++ l) w) := by
  induction atoms generalizing l h r with
  | nil => simp [rightTotal, inTape, leftStack, run]
  | cons a as ih =>
    simp only [rightTotal, inTape, List.map_cons, List.sum_cons, List.flatMap_cons, List.append_assoc]
    rw [run_add, run_atom]
    simp only [Option.bind_some]
    change run (rightTotal as) (atHead .b _ _ _ (inTape as ++ w)) = _
    rw [ih]
    cases as with
    | nil => simp [inTape, leftStack, atHead]
    | cons b bs =>
      simp [atHead, leftStack, inTape, Int.add_assoc]
      congr 1 <;> omega

/-- Exact stopping and cut predicates at an atom boundary. -/
theorem halt_at_boundary (l w : List Bool) (h r : Int) :
    run 2 (atHead .b h r l (true :: false :: false :: w)) =
    some (atHead .f (h+2) (max r (h+2)) (false :: false :: l) (false :: w)) ∧
    step (atHead .f (h+2) (max r (h+2)) (false :: false :: l) (false :: w)) = none := by
  constructor
  · simp [atHead, run, step, rule, Int.add_assoc]
    congr 1 <;> omega
  · rfl

theorem f_at_boundary (l w : List Bool) (h r : Int) :
    run 2 (atHead .b h r l (true :: false :: w)) =
    some (atHead .f (h+2) (max r (h+2)) (false :: false :: l) w) := by
  simp [atHead, run, step, rule, Int.add_assoc]
  congr 1 <;> omega

/-- The first symbol of a reversed stack is under the head. -/
def leftInput (q : State) (h r : Int) (rev w : List Bool) : Config :=
  atHead q h r rev.tail (rev.headD false :: w)

def isReturn (q : State) : Prop := q = .c ∨ q = .e

theorem retState_ok (a : Atom) : isReturn (retState a) := by
  cases a with
  | ordinary k => cases k <;> simp [isReturn, retState]
  | token => simp [isReturn, retState]

theorem zeros_in_e (n : Nat) (l w : List Bool) (h r : Int) :
    run n (leftInput .e h r (List.replicate n false ++ l) w) =
    some (leftInput .e (h - n) r l (List.replicate n true ++ w)) := by
  induction n generalizing h w with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.add_comm n 1, run_add]
    have hstep :
        run 1 (leftInput .e h r (List.replicate (1+n) false ++ l) w) =
          some (leftInput .e (h-1) r (List.replicate n false ++ l) (true :: w)) := by
      rw [Nat.add_comm, List.replicate_succ]
      rfl
    rw [hstep]
    simp only [Option.bind_some]
    rw [ih]
    simp only [Int.natCast_add, Int.natCast_one]
    rw [Nat.add_comm, List.replicate_succ', List.append_assoc, List.singleton_append]
    congr 2 <;> omega

theorem return_prefix (q : State) (hq : isReturn q) (k : Nat) (l w : List Bool) (h r : Int) :
    run 4 (leftInput q h r (pushed (.ordinary (k+1)) ++ l) w) =
    some (leftInput .e (h-4) r (List.replicate k false ++ l)
      (false :: true :: true :: retBit q :: w)) := by
  rcases hq with rfl | rfl <;>
    simp [pushed, leftInput, atHead, List.replicate_succ, run, step, rule, retBit]
  all_goals omega

theorem return_atom (q : State) (hq : isReturn q) (a : Atom) (l w : List Bool) (h r : Int) :
    run (input a).length (leftInput q h r (pushed a ++ l) w) =
    some (leftInput (retState a) (h - (input a).length) r l (output q a ++ w)) := by
  cases a with
  | token =>
    rcases hq with rfl | rfl <;>
      simp [input, pushed, output, retState, leftInput, atHead, run, step, rule, retBit]
    all_goals omega
  | ordinary k =>
    cases k with
    | zero =>
      rcases hq with rfl | rfl <;>
        simp [input, pushed, output, retState, leftInput, atHead, run, step, rule, retBit]
      all_goals omega
    | succ k =>
      have hn : (input (.ordinary (k+1))).length = 4 + k := by
        simp [input]; omega
      rw [hn, run_add, return_prefix q hq]
      simp only [Option.bind_some, retState, output, List.append_assoc, List.cons_append]
      rw [zeros_in_e]
      congr 2 <;> omega

def pop : State → List Atom → State × List Bool
  | q, [] => (q, [])
  | q, a :: rest =>
    let next := pop (retState a) rest
    (next.1, next.2 ++ output q a)

def retTotal (rev : List Atom) : Nat := (rev.map (fun a => (input a).length)).sum

theorem pop_state (q : State) (hq : isReturn q) (rev : List Atom) :
    isReturn (pop q rev).1 := by
  induction rev generalizing q with
  | nil => exact hq
  | cons a rest ih => exact ih (retState a) (retState_ok a)

theorem return_stack (q : State) (hq : isReturn q) (rev : List Atom)
    (l w : List Bool) (h r : Int) :
    run (retTotal rev) (leftInput q h r (rev.flatMap pushed ++ l) w) =
    some (leftInput (pop q rev).1 (h - retTotal rev) r l ((pop q rev).2 ++ w)) := by
  induction rev generalizing q h w with
  | nil => simp [pop, retTotal, run]
  | cons a rest ih =>
    simp only [retTotal, List.map_cons, List.sum_cons, List.flatMap_cons, List.append_assoc]
    rw [run_add, return_atom q hq]
    simp only [Option.bind_some]
    change run (retTotal rest) _ = _
    rw [ih (retState a) (retState_ok a)]
    simp [pop, List.append_assoc, retTotal]
    have hh : h - (input a).length - (List.map (fun a => (input a).length) rest).sum =
        h - ((input a).length + (List.map (fun a => (input a).length) rest).sum : Nat) := by
      omega
    rw [Int.natCast_add] at hh
    rw [hh]

theorem reverse_count (atoms : List Atom) : retTotal atoms.reverse = (inTape atoms).length := by
  unfold retTotal
  rw [List.map_reverse, List.sum_reverse]
  simp [inTape]

theorem entry (l w : List Bool) (h r : Int) :
    run 1 (atHead .a h r l (false :: w)) =
    some (atHead .b (h+1) (max r (h+1)) (true :: l) w) := rfl

theorem turn (l w : List Bool) (h r : Int) :
    run 1 (atHead .b h r l (false :: w)) =
    some (leftInput .c (h-1) r l (true :: w)) := rfl

theorem marker (q : State) (hq : isReturn q) (l w : List Bool) (h r : Int) :
    run 1 (leftInput q h r (true :: l) w) =
    some (leftInput .a (h-1) r l (retBit q :: w)) := by
  rcases hq with rfl | rfl <;> rfl

def tripCost (atoms : List Atom) : Nat :=
  1 + (rightTotal atoms + (1 + (retTotal atoms.reverse + 1)))

/-- A complete trip from a fresh blank on the left.
    The input after the marker is a list of complete atoms and its first B0. -/
theorem run_trip (atoms : List Atom) (l w : List Bool) (h r : Int) :
    run (tripCost atoms) (atHead .a h r l (false :: (inTape atoms ++ false :: w))) =
    some (leftInput .a (h-1) (max r (h+1+(inTape atoms).length)) l
      (retBit (pop .c atoms.reverse).1 :: ((pop .c atoms.reverse).2 ++ true :: w))) := by
  unfold tripCost
  rw [run_add, entry]
  simp only [Option.bind_some]
  rw [run_add, run_atoms]
  simp only [Option.bind_some]
  rw [run_add, turn]
  simp only [Option.bind_some]
  change run (retTotal atoms.reverse + 1)
    (leftInput .c _ _ (atoms.reverse.flatMap pushed ++ true :: l) (true :: w)) = _
  rw [run_add, return_stack .c (Or.inl rfl)]
  simp only [Option.bind_some]
  rw [marker _ (pop_state .c (Or.inl rfl) _)]
  rw [reverse_count]
  have hpos : h + 1 + (inTape atoms).length - 1 - (inTape atoms).length - 1 = h - 1 := by omega
  rw [hpos]
  have hrecord : (if atoms.isEmpty then max r (h+1)
    else max (max r (h+1)) (h+1+(inTape atoms).length)) = max r (h+1+(inTape atoms).length) := by
    cases atoms with
    | nil => simp [inTape]
    | cons a rest => simp; omega
  rw [hrecord]

theorem pop_append (q : State) (xs ys : List Atom) :
    pop q (xs ++ ys) =
      ((pop (pop q xs).1 ys).1, (pop (pop q xs).1 ys).2 ++ (pop q xs).2) := by
  induction xs generalizing q with
  | nil => simp [pop]
  | cons a rest ih => simp [pop, ih, List.append_assoc]

def nextState : List Atom → State
  | [] => .c
  | a :: _ => retState a

def paint : List Atom → List Bool
  | [] => []
  | a :: rest => output (nextState rest) a ++ paint rest

theorem pop_view (atoms : List Atom) : pop .c atoms.reverse = (nextState atoms, paint atoms) := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
    simp [List.reverse_cons, pop_append, ih, pop, nextState, paint]

theorem fresh_guard (atoms : List Atom) (tail : List Bool) :
    let w := retBit (nextState atoms) :: (paint atoms ++ true :: tail)
    w.headD false = false ∨ w.take 2 = [true, true] := by
  cases atoms with
  | nil => simp [nextState, paint, retBit]
  | cons a rest =>
    cases a with
    | token => simp [nextState, paint, retBit, retState]
    | ordinary k => cases k <;> simp [nextState, paint, retBit, retState, output]

/-- When the marker is zero, the forced three-step trip writes two 1s at the left. -/
theorem blip (l w : List Bool) (h r : Int) :
    run 3 (atHead .a h r l (false :: false :: w)) =
      some (leftInput .a (h-1) (max r (h+1)) l (true :: true :: w)) := by
  simpa [tripCost, rightTotal, retTotal, inTape, pop, retBit] using run_trip [] l w h r

theorem read_f_after_atoms (atoms : List Atom) (l w : List Bool) (h r : Int) :
    ∃ c, run (1 + (rightTotal atoms + 2))
      (atHead .a h r l (false :: (inTape atoms ++ true :: false :: w))) = some c ∧
      c.state = .f ∧ c.head = h + (inTape atoms).length + 3 ∧ c.right = w := by
  rw [run_add, entry]
  simp only [Option.bind_some]
  rw [run_add, run_atoms]
  simp only [Option.bind_some]
  rw [f_at_boundary]
  exact ⟨_, rfl, rfl, by simp [atHead]; omega, rfl⟩

#print axioms run_atoms
#print axioms halt_at_boundary
#print axioms return_stack
#print axioms run_trip
#print axioms fresh_guard
#print axioms blip
#print axioms read_f_after_atoms

end TripTransducer
end Holdout696
