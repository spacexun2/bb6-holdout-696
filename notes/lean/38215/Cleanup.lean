import Lean

namespace T38215

inductive State where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- The left list is read outward from the head. The right list includes the scanned cell.
Both lists have implicit zero padding. -/
structure Config where
  state : State
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def headBit : List Bool → Bool
  | [] => false
  | b :: _ => b

def tail : List Bool → List Bool
  | [] => []
  | _ :: rest => rest

def goRight (q : State) (b : Bool) (left right : List Bool) : Option Config :=
  some ⟨q, b :: left, tail right⟩

def goLeft (q : State) (b : Bool) (left right : List Bool) : Option Config :=
  some ⟨q, tail left, headBit left :: b :: tail right⟩

/-- Exact transition table, including the single undefined transition F0. -/
def step (c : Config) : Option Config :=
  let l := c.left
  let r := c.right
  match c.state, headBit r with
  | .A, false => goRight .B true l r
  | .A, true => goLeft .E false l r
  | .B, false => goLeft .C false l r
  | .B, true => goRight .B false l r
  | .C, false => goRight .D true l r
  | .C, true => goLeft .D true l r
  | .D, false => goRight .A true l r
  | .D, true => goLeft .F true l r
  | .E, false => goLeft .B false l r
  | .E, true => goLeft .E true l r
  | .F, false => none
  | .F, true => goLeft .B true l r

def run : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c => (step c).bind (run n)

theorem run_join {u v w : Config} (a b : Nat)
    (h₁ : run a u = some v) (h₂ : run b v = some w) :
    run (a+b) u = some w := by
  induction a generalizing u with
  | zero =>
    simp [run] at h₁
    subst u
    simpa using h₂
  | succ a ih =>
    cases hstep : step u with
    | none => simp [run, hstep] at h₁
    | some u' =>
      have hu' : run a u' = some v := by simpa [run, hstep] using h₁
      simpa [Nat.succ_add, run, hstep] using (ih hu')

abbrev ones (n : Nat) := List.replicate n true
abbrev zeros (n : Nat) := List.replicate n false

/-- First enter a wrapped trip, then follow its return on an input starting 11. -/
theorem bridge32 (L Z : List Bool) :
    run 32 ⟨.B, L, [true, true, true, true, false, true, true] ++ Z⟩ =
      some ⟨.E, L, [true, true, true, true, false, true, false] ++ Z⟩ := by
  rfl

theorem replicate_snoc (m : Nat) (b : Bool) (L : List Bool) :
    List.replicate m b ++ b :: L = List.replicate (m+1) b ++ L := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

theorem walkE (m : Nat) (L Y : List Bool) :
    run (m+1) ⟨.E, ones m ++ false :: L, true :: Y⟩ =
      some ⟨.E, L, false :: (ones (m+1) ++ Y)⟩ := by
  induction m generalizing Y with
  | zero => rfl
  | succ m ih =>
    change run (m+1) ⟨.E, ones m ++ false :: L, true :: true :: Y⟩ =
      some ⟨.E, L, false :: (ones (m+2) ++ Y)⟩
    rw [← replicate_snoc (m+1) true Y]
    exact ih (true :: Y)

theorem turn4 (L Z : List Bool) :
    run 4 ⟨.E, false :: false :: L, false :: Z⟩ =
      some ⟨.A, true :: true :: L, false :: Z⟩ := by rfl

theorem clearB (m : Nat) (L Y : List Bool) :
    run m ⟨.B, L, ones m ++ Y⟩ =
      some ⟨.B, zeros m ++ L, Y⟩ := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    change run m ⟨.B, false :: L, ones m ++ Y⟩ =
      some ⟨.B, zeros (m+1) ++ L, Y⟩
    rw [← replicate_snoc m false L]
    exact ih (false :: L)

theorem sweepA (n : Nat) (L Y : List Bool) :
    run (n+5) ⟨.A, L, false :: (ones (n+1) ++ false :: Y)⟩ =
      some ⟨.A, true :: true :: (zeros n ++ true :: L), Y⟩ := by
  have a : run 1 ⟨.A, L, false :: (ones (n+1) ++ false :: Y)⟩ =
      some ⟨.B, true :: L, ones (n+1) ++ false :: Y⟩ := rfl
  have b := clearB (n+1) (true :: L) (false :: Y)
  have c : run 3 ⟨.B, zeros (n+1) ++ true :: L, false :: Y⟩ =
      some ⟨.A, true :: true :: (zeros n ++ true :: L), Y⟩ := rfl
  have d := run_join (1+(n+1)) 3 (run_join 1 (n+1) a b) c
  rw [show n+5 = 1+(n+1)+3 by omega]
  exact d

/-- A shared length is retained through the B exit, E walk and next wrapped A call.
The theorem is conditional on the input tape shape, with both exterior lists arbitrary. -/
theorem cleanup_B_111011 (m : Nat) (L Z : List Bool) :
    run (45 + 2*m) ⟨.B, ones m ++ false :: false :: false :: L,
                    [true,true,true,true,false,true,true] ++ Z⟩ =
      some ⟨.A, true :: true :: (zeros (m+3) ++ true :: true :: true :: L),
        true :: false :: Z⟩ := by
  have a := bridge32 (ones m ++ false :: false :: false :: L) Z
  have b := walkE m (false :: false :: L) ([true,true,true,false,true,false] ++ Z)
  have shape : ones (m+1) ++ ([true,true,true,false,true,false] ++ Z) =
      ones (m+4) ++ false :: true :: false :: Z := by
    change ones (m+1) ++ (ones 3 ++ false :: true :: false :: Z) = _
    rw [← List.append_assoc, List.replicate_append_replicate]
  rw [shape] at b
  have c := turn4 L (ones (m+4) ++ false :: true :: false :: Z)
  have d := sweepA (m+3) (true :: true :: L) (true :: false :: Z)
  have ab := run_join 32 (m+1) a b
  have abc := run_join (32+(m+1)) 4 ab c
  have abcd := run_join (32+(m+1)+4) (m+3+5) abc d
  rw [show 45+2*m = 32+(m+1)+4+(m+3+5) by omega]
  exact abcd

/-- If the residual child chain has reached E at this first block, the six-step
cleanup passes to B at the exposed next bank bit. -/
theorem residualExit6 (L Y : List Bool) :
    run 6 ⟨.E, [false,false,true,true,true] ++ L, true :: Y⟩ =
      some ⟨.B, tail L, headBit L :: ([true,true,true,false,false,true] ++ Y)⟩ := by
  rfl

/-- With an exposed one, the same exit immediately builds the wrapper for the next call. -/
theorem residualReentry13 (L Y : List Bool) :
    run 13 ⟨.E, [false,false,true,true,true,true] ++ L, true :: Y⟩ =
      some ⟨.A, [true,true,false,false,false] ++ L, false :: true :: Y⟩ := by
  rfl

/-- A zero at the high end of the residual cleanup can be removed safely
if it is the last cell of a zero triple and the next cell on the right is one. -/
theorem exposedZero7 (L Y : List Bool) :
    run 7 ⟨.B, false :: false :: L, false :: true :: Y⟩ =
      some ⟨.B, tail L, headBit L :: ([false,true,true,false] ++ Y)⟩ := by
  rfl

/-- If the next bank digit is also zero, a second exact branch peels it
when the emitted word starts 011011. -/
theorem exposedZero23 (L Y : List Bool) :
    run 23 ⟨.B, false :: false :: L,
        false :: ([false,true,true,false,true,true] ++ Y)⟩ =
      some ⟨.B, tail L, headBit L :: ([false,true,true,true,true,false,true,false,true] ++ Y)⟩ := by
  rfl

/-- Beyond an exhausted bank in a blank exterior, the next two exposed
zero triples take the machine to E on a block of four, before the next left exit. -/
theorem exhaustedBankRoot34 (L Y : List Bool) :
    run 34 ⟨.E, [false,false,true,true,true] ++ zeros 6 ++ L, true :: Y⟩ =
      some ⟨.E, false :: L,
        [true,true,true,true,false,true,false,true,false,false,true] ++ Y⟩ := by
  rfl

#print axioms cleanup_B_111011
#print axioms residualExit6
#print axioms residualReentry13
#print axioms exposedZero7
#print axioms exposedZero23
#print axioms exhaustedBankRoot34

end T38215

