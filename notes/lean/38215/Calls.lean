import Frame

namespace T38215

theorem frameFirst (r : Nat) (d : StopDigit) (X : List Bool) :
    Ordinary (7927+16*r+extra d)
      (quadFrame0 ++ (copies (bits "1001") r ++ (digitIn d ++ X)))
      (quadFrame1 ++ (copies (bits "0111") r ++ (digitOut d ++ X))) := by
  intro L
  have a := frameEntry L (copies (bits "1001") r ++ (digitIn d ++ X))
  have b := incrementBase4 r d
    (bits "110111011101110001110111011100011111111111111100011101110111" ++ L) X
  have c := frameReturn L (copies (bits "0111") r ++ (digitOut d ++ X))
  have ab := run_join 3805 (16*r+6+extra d) a b
  have abc := run_join (3805+(16*r+6+extra d)) 4116 ab c
  rw [show 7927+16*r+extra d = (3805+(16*r+6+extra d))+4116 by omega]
  exact abc

/-- Ordinary calls share the right-word interface. Their intervening
left-side scheduling is not counted in this relation. -/
inductive Calls : Nat → Nat → List Bool → List Bool → Prop
  | nil (W) : Calls 0 0 W W
  | cons {n c t : Nat} {W V U : List Bool} :
      Ordinary c W V → Calls n t V U → Calls (n+1) (c+t) W U

theorem frameEight (r : Nat) (d : StopDigit) (X : List Bool) :
    Calls 8 (8134+16*r+extra d)
      (quadFrame0 ++ (copies (bits "1001") r ++ (digitIn d ++ X)))
      (quadFrame0 ++ (copies (bits "0111") r ++ (digitOut d ++ X))) := by
  let Z := copies (bits "0111") r ++ (digitOut d ++ X)
  have h := Calls.cons (frameFirst r d X) <|
    Calls.cons (frameShort1 Z) <|
    Calls.cons (frameShort2 Z) <|
    Calls.cons (frameShort3 Z) <|
    Calls.cons (frameShort4 Z) <|
    Calls.cons (frameShort5 Z) <|
    Calls.cons (frameShort6 Z) <|
    Calls.cons (frameShort7 Z) (Calls.nil (quadFrame0 ++ Z))
  rw [show 8134+16*r+extra d = (7927+16*r+extra d)+207 by omega]
  exact h

#print axioms frameFirst
#print axioms frameEight

end T38215
