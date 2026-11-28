import Std

namespace R02G1Ladder

set_option maxHeartbeats 30000

inductive Q where
  | A | B | C | D | E | F
  deriving DecidableEq

def delta : Q → Bool → Option (Bool × Bool × Q)
  | .A, false => some (true,  false, .B)
  | .A, true  => some (false, false, .F)
  | .B, false => some (true,  false, .C)
  | .B, true  => some (false, false, .A)
  | .C, false => some (true,  true,  .D)
  | .C, true  => some (true,  false, .B)
  | .D, false => some (true,  true,  .E)
  | .D, true  => some (false, true,  .D)
  | .E, false => some (true,  true,  .B)
  | .E, true  => some (false, true,  .B)
  | .F, false => some (false, false, .B)
  | .F, true  => none

/-- The second list starts at the head. The first list runs outward,
    nearest first. An empty list marks the edge of the local computation. -/
abbrev Config := Q × List Bool × List Bool

def next : Config → Option Config
  | (q, out, bit::rest) => do
    let (written, inward, state) ← delta q bit
    if inward then
      some (state, written::out, rest)
    else
      match out with
      | [] => none
      | read::tail => some (state, tail, read::written::rest)
  | (_,_,[]) => none

def run : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c => (next c).bind (run n)

theorem run_add (a b : Nat) (c : Config) :
    run (a+b) c = (run a c).bind (run b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega, run, run]
    cases h : next c <;> simp [ih]

theorem join {a b : Nat} {x y z : Config}
    (first : run a x = some y) (second : run b y = some z) :
    run (a+b) x = some z := by
  rw [run_add, first]
  exact second

open Q

def BeforeF (n : Nat) (c : Config) : Prop :=
  ∀ t, t < n → ∃ c', run t c = some c' ∧ c'.1 ≠ F

theorem before_join {a b : Nat} {x y : Config} (cut : run a x = some y)
    (h1 : BeforeF a x) (h2 : BeforeF b y) : BeforeF (a+b) x := by
  intro t ht
  by_cases inFirst : t < a
  · exact h1 t inFirst
  · obtain ⟨c',hc,hq⟩ := h2 (t-a) (by omega)
    have total : a+(t-a) = t := by omega
    exact ⟨c',total ▸ join cut hc,hq⟩

def extend (out : List Bool) := true::true::false::false::out
def endcap (tail : List Bool) :=
  [false,true,false,true,false,true,false,false,false,false] ++ tail

/-- A ladder block contributes 0101 before the endcap and never contacts F. -/
theorem rung (out rest : List Bool) :
    run 6 (D,out,true::true::false::true::false::true::rest) =
      some (D,extend out,true::true::rest) := by
  simp [run,next,delta,extend]

theorem rung_safe (out rest : List Bool) :
    BeforeF 6 (D,out,true::true::false::true::false::true::rest) := by
  intro t ht
  have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  rcases cases with h|h|h|h|h|h <;> subst t <;> simp [run,next,delta]

def pairs (j : Nat) (tail : List Bool) : List Bool :=
  match j with
  | 0 => tail
  | j+1 => false::true::false::true::pairs j tail

def outside (j : Nat) (out : List Bool) : List Bool :=
  match j with
  | 0 => out
  | j+1 => outside j (extend out)

theorem ladder (j : Nat) (out tail : List Bool) :
    run (6*j) (D,out,true::true::pairs j (endcap tail)) =
      some (D,outside j out,true::true::endcap tail) := by
  induction j generalizing out with
  | zero => rfl
  | succ j ih =>
    rw [show 6*(j+1) = 6+6*j by omega,run_add]
    simp only [pairs,outside]
    rw [rung]
    exact ih (extend out)

theorem ladder_safe (j : Nat) (out tail : List Bool) :
    BeforeF (6*j) (D,out,true::true::pairs j (endcap tail)) := by
  induction j generalizing out with
  | zero => intro t ht; omega
  | succ j ih =>
    rw [show 6*(j+1) = 6+6*j by omega]
    exact before_join (rung _ _) (rung_safe _ _) (ih (extend out))

def finish (out tail : List Bool) : Config :=
  (B, true::true::false::false::out,
   false::false::false::false::true::false::true::true::tail)

def end1 (out tail : List Bool) : Config :=
  (D,extend out,[true,true,false,true,false,false,false,false]++tail)
def end2 (out tail : List Bool) : Config :=
  (D,extend (extend out),[true,false,false,false]++tail)
def end3 (out tail : List Bool) : Config :=
  (A,extend (extend out),[false,false,true,true]++tail)

theorem end_first (out tail : List Bool) :
    run 6 (D,out,true::true::endcap tail) = some (end1 out tail) := by
  simp [endcap,end1,rung]

theorem end_second (out tail : List Bool) :
    run 6 (end1 out tail) = some (end2 out tail) := by
  simp [run,next,delta,end1,end2,extend]

theorem end_third (out tail : List Bool) :
    run 6 (end2 out tail) = some (end3 out tail) := by
  simp [run,next,delta,end2,end3,extend]

theorem end_next (out tail : List Bool) :
    run 3 (end3 out tail) =
      some (F,false::true::true::false::false::out,
            false::false::false::true::false::true::true::tail) ∧
    run 4 (end3 out tail) = some (finish out tail) := by
  constructor <;> simp [run,next,delta,end3,finish,extend]

theorem lastF0 (out tail : List Bool) :
    run 21 (D,out,true::true::endcap tail) =
      some (F,false::true::true::false::false::out,
            false::false::false::true::false::true::true::tail) ∧
    run 22 (D,out,true::true::endcap tail) = some (finish out tail) := by
  have common := join (join (end_first out tail) (end_second out tail)) (end_third out tail)
  exact ⟨join common ((end_next out tail).1),join common ((end_next out tail).2)⟩

theorem last_safe (out tail : List Bool) :
    BeforeF 21 (D,out,true::true::endcap tail) := by
  have first : BeforeF 6 (D,out,true::true::endcap tail) := rung_safe _ _
  have second : BeforeF 6 (end1 out tail) := by
    intro t ht
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst t <;> simp [run,next,delta,end1,extend]
  have third : BeforeF 6 (end2 out tail) := by
    intro t ht
    have cases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst t <;> simp [run,next,delta,end2,extend]
  have last : BeforeF 3 (end3 out tail) := by
    intro t ht
    have cases : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases cases with h|h|h <;> subst t <;> simp [run,next,delta,end3,extend]
  exact before_join (end_first out tail) first
    (before_join (end_second out tail) second (before_join (end_third out tail) third last))

/-- At the specified contact in this ladder and endcap, the F read is zero.
    Both untouched lists are arbitrary. -/
theorem contact (j : Nat) (out tail : List Bool) :
    run (6*j+21) (D,out,true::true::pairs j (endcap tail)) =
      some (F,false::true::true::false::false::outside j out,
            false::false::false::true::false::true::true::tail) ∧
    run (6*j+22) (D,out,true::true::pairs j (endcap tail)) =
      some (finish (outside j out) tail) := by
  have hi := ladder j out tail
  have hf := lastF0 (outside j out) tail
  exact ⟨join hi hf.1,join hi hf.2⟩

theorem noEarlierF (j : Nat) (out tail : List Bool) :
    BeforeF (6*j+21) (D,out,true::true::pairs j (endcap tail)) :=
  before_join (ladder j out tail) (ladder_safe j out tail) (last_safe (outside j out) tail)

def port (b : Bool) (out tail : List Bool) : Config :=
  (E,[true,false,false,false,false]++out,[true,b,false,false,false]++tail)

def normalizedPort (tag : Bool) (out tail : List Bool) : Config :=
  (E,[true,false,false,tag,false]++out,[true,false,false,false,false]++tail)

theorem markWrapper (out tail : List Bool) :
    run 10 (port true out tail) = some (normalizedPort true out tail) := by
  let mark : Config :=
    (B,[false,false]++out,[false,true,false,true,false,false,false,false]++tail)
  have first : run 5 (port true out tail) = some mark := by
    simp [mark,port,run,next,delta]
  have second : run 5 mark = some (normalizedPort true out tail) := by
    simp [mark,normalizedPort,run,next,delta]
  exact join first second

def capGate (tag : Bool) (out tail : List Bool) : Config :=
  (B,[tag,false]++out,[false,false,false,false,true,false,true,true]++tail)

theorem capGateReached (tag : Bool) (out tail : List Bool) :
    run 13 (normalizedPort tag out tail) = some (capGate tag out tail) := by
  let firstB : Config :=
    (B,[true,true,false,true,true,false,false,tag,false]++out,false::tail)
  let firstC : Config :=
    (C,[true,false,true,true,false,false,tag,false]++out,[true,true]++tail)
  have first : run 6 (normalizedPort tag out tail) = some firstB := by
    simp [normalizedPort,firstB,run,next,delta]
  have second : run 1 firstB = some firstC := by
    simp [firstB,firstC,run,next,delta]
  have third : run 6 firstC = some (capGate tag out tail) := by
    simp [firstC,capGate,run,next,delta]
  exact join (join first second) third

def endPortA (out tail : List Bool) : Config :=
  (A,out,[false,false,true,false,true,true,true,false,true,true]++tail)
def endPortB (out tail : List Bool) : Config :=
  (B,out,[false,true,true,false,false,false,true,false,true,true]++tail)

theorem gateA (out tail : List Bool) :
    run 10 (capGate false out tail) = some (endPortA out tail) := by
  let mark : Config :=
    (B,[true,true,false,true,false]++out,[false,true,false,true,true]++tail)
  have first : run 5 (capGate false out tail) = some mark := by
    simp [capGate,mark,run,next,delta]
  have second : run 5 mark = some (endPortA out tail) := by
    simp [mark,endPortA,run,next,delta]
  exact join first second

theorem gateB (out tail : List Bool) :
    run 2 (capGate true out tail) = some (endPortB out tail) := by
  simp [capGate,endPortB,run,next,delta]

/-- The first five inward cells are 1b000. The cap sets the cut state
    by b, independently of both outside words. -/
theorem cutType (out tail : List Bool) :
    run 23 (port false out tail) = some (endPortA out tail) ∧
    run 25 (port true out tail) = some (endPortB out tail) := by
  exact ⟨join (capGateReached false _ _) (gateA _ _),
         join (join (markWrapper _ _) (capGateReached true _ _)) (gateB _ _)⟩

#print axioms rung
#print axioms ladder
#print axioms contact
#print axioms noEarlierF
#print axioms cutType

end R02G1Ladder
