import Lean

namespace Pascal58953.Raw

/-- Main transition table at the E-start normalization used for #58953.
The right word includes the scanned cell as its lowest bit. -/
structure Tape where
  left : Nat
  right : Nat
  state : Nat
  head : Int

def instructions : List (Option (Nat × Bool × Nat)) :=
  [some (1,true,1), some (0,false,4),
   some (1,true,2), some (1,true,1),
   some (1,true,3), some (0,true,0),
   some (0,true,4), none,
   some (1,false,5), some (1,false,0),
   some (1,false,0), some (1,false,5)]

def step (t : Tape) : Option Tape := do
  let (bit,goRight,state) ← instructions[2*t.state+t.right%2]?.getD none
  if goRight then return ⟨2*t.left+bit,t.right/2,state,t.head+1⟩
  else return ⟨t.left/2,t.left%2+2*bit+4*(t.right/2),state,t.head-1⟩

def run : Nat → Tape → Option Tape
  | 0, t => some t
  | n+1, t => (step t).bind (run n)

def blank : Tape := ⟨0,0,0,0⟩

def atCell (t : Tape) (pos : Int) : Bool :=
  if t.head≤pos then t.right.testBit (pos-t.head).toNat
  else t.left.testBit (t.head-pos-1).toNat

def observation (n q : Nat) (head lo : Int) (word : String) : Bool :=
  match run n blank with
  | none => false
  | some t => t.state==q && t.head==head &&
    ((List.range word.length).map (fun (j : Nat) => atCell t (lo+Int.ofNat j))) ==
      word.toList.map (· == '1')

theorem interiorDoubleZeroAt16 :
    observation 16 0 2 (-3) "11110011" = true := by decide +kernel

theorem interiorDoubleZeroAfterListAnchor :
    observation 66 0 (-2) (-6) "11100101011111" = true := by decide +kernel

#print axioms interiorDoubleZeroAt16
#print axioms interiorDoubleZeroAfterListAnchor

end Pascal58953.Raw
