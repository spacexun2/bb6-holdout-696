import Rail

namespace T38215

inductive StopDigit where
  | zero | one | two

def digitIn : StopDigit → List Bool
  | .zero => bits "0111"
  | .one => bits "1011"
  | .two => bits "0101"

def digitOut : StopDigit → List Bool
  | .zero => bits "1011"
  | .one => bits "0101"
  | .two => bits "1001"

def extra : StopDigit → Nat
  | .zero => 0
  | .one => 8
  | .two => 0

/-- Go right one carried digit, keeping the next digit's guard 01. -/
theorem carryDown6 (L X : List Bool) :
    run 6 ⟨.B, bits "01" ++ L, bits "1001" ++ X⟩ =
      some ⟨.B, bits "01" ++ (bits "1101" ++ L), X⟩ := by rfl

/-- Restore one carried digit as zero on the way back to the caller. -/
theorem carryUp10 (L X : List Bool) :
    run 10 ⟨.E, bits "1101" ++ L, bits "11" ++ X⟩ =
      some ⟨.E, L, bits "11" ++ (bits "0111" ++ X)⟩ := by rfl

theorem digitStop (d : StopDigit) (L X : List Bool) :
    run (6+extra d) ⟨.B, bits "01" ++ L, digitIn d ++ X⟩ =
      some ⟨.E, L, bits "11" ++ (digitOut d ++ X)⟩ := by
  cases d <;> rfl

/-- Digits are low-first. Any finite carried prefix is allowed; the unread
suffix after the first non-three digit is arbitrary and is preserved. -/
theorem incrementBase4 (r : Nat) (d : StopDigit) (L X : List Bool) :
    run (16*r+6+extra d)
      ⟨.B, bits "01" ++ L, copies (bits "1001") r ++ (digitIn d ++ X)⟩ =
    some ⟨.E, L, bits "11" ++ (copies (bits "0111") r ++ (digitOut d ++ X))⟩ := by
  induction r generalizing L with
  | zero => exact digitStop d L X
  | succ r ih =>
    have a := carryDown6 L (copies (bits "1001") r ++ (digitIn d ++ X))
    have b := ih (bits "1101" ++ L)
    have c := carryUp10 L (copies (bits "0111") r ++ (digitOut d ++ X))
    have ab := run_join 6 (16*r+6+extra d) a b
    have abc := run_join (6+(16*r+6+extra d)) 10 ab c
    rw [show 16*(r+1)+6+extra d = 6+(16*r+6+extra d)+10 by omega]
    exact abc

#print axioms incrementBase4

end T38215

