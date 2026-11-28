import PhaseMacros

namespace T38215

set_option maxRecDepth 8000

set_option maxHeartbeats 3000000

def bits (s : String) : List Bool := s.toList.map (· == '1')

/- Generated from the original table by branch.py. The fixed coordinates are -51..-7. -/

def frame0 (L Z : List Bool) : Config := ⟨.B, bits "111110001111110000000001" ++ L, bits "111101110011001011101" ++ Z⟩

def frame1 (L Z : List Bool) : Config := ⟨.E, bits "110111000001111111110000000001" ++ L, bits "111110111101101" ++ Z⟩

def frame2 (L Z : List Bool) : Config := ⟨.E, bits "0001110111000111000111110000000001" ++ L, bits "11011101101" ++ Z⟩

def frame3 (L Z : List Bool) : Config := ⟨.E, bits "1000000000111111110000000001" ++ L, bits "10011110101101101" ++ Z⟩

def frame4 (L Z : List Bool) : Config := ⟨.A, bits "110111111000111111110000000001" ++ L, bits "111110111010101" ++ Z⟩

def frame5 (L Z : List Bool) : Config := ⟨.B, bits "0000111111111111110000000001" ++ L, bits "01111110101010101" ++ Z⟩

def frame6 (L Z : List Bool) : Config := ⟨.B, bits "001111110111000000000000001110000001" ++ L, bits "001010101" ++ Z⟩

def frame7 (L Z : List Bool) : Config := ⟨.A, bits "11000111000000001110000001" ++ L, bits "0110011110111100101" ++ Z⟩

def frame8 (L Z : List Bool) : Config := ⟨.D, bits "1000001110000001" ++ L, bits "00111111111101011110101100101" ++ Z⟩

def frame9 (L Z : List Bool) : Config := ⟨.B, bits "0000111000001110000001" ++ L, bits "00111101111110111011110" ++ Z⟩

def frame10 (L Z : List Bool) : Config := ⟨.E, bits "11110111000111111000001110000001" ++ L, bits "1110101011110" ++ Z⟩

def frame11 (L Z : List Bool) : Config := ⟨.B, bits "0001110111000000000111001110000001" ++ L, bits "10101011110" ++ Z⟩

def frame12 (L Z : List Bool) : Config := ⟨.B, bits "000111000111001110000001" ++ L, bits "111101011110111101110" ++ Z⟩

def frame13 (L Z : List Bool) : Config := ⟨.A, bits "1111111111000111001110000001" ++ L, bits "11011110101101110" ++ Z⟩

def frame14 (L Z : List Bool) : Config := ⟨.A, bits "1111000000111111001110000001" ++ L, bits "11111110111010110" ++ Z⟩

def frame15 (L Z : List Bool) : Config := ⟨.B, bits "0111110111000111111111001110000001" ++ L, bits "01101010110" ++ Z⟩

def frame16 (L Z : List Bool) : Config := ⟨.A, bits "111101" ++ L, bits "110100111111111111111101011110101010110" ++ Z⟩

def frame17 (L Z : List Bool) : Config := ⟨.B, bits "" ++ L, bits "101111010100111111111111111101011110101010110" ++ Z⟩

theorem chunk0 (L Z : List Bool) : run 100 (frame0 L Z) = some (frame1 L Z) := by rfl

theorem chunk1 (L Z : List Bool) : run 100 (frame1 L Z) = some (frame2 L Z) := by rfl

theorem chunk2 (L Z : List Bool) : run 100 (frame2 L Z) = some (frame3 L Z) := by rfl

theorem chunk3 (L Z : List Bool) : run 100 (frame3 L Z) = some (frame4 L Z) := by rfl

theorem chunk4 (L Z : List Bool) : run 100 (frame4 L Z) = some (frame5 L Z) := by rfl

theorem chunk5 (L Z : List Bool) : run 100 (frame5 L Z) = some (frame6 L Z) := by rfl

theorem chunk6 (L Z : List Bool) : run 100 (frame6 L Z) = some (frame7 L Z) := by rfl

theorem chunk7 (L Z : List Bool) : run 100 (frame7 L Z) = some (frame8 L Z) := by rfl

theorem chunk8 (L Z : List Bool) : run 100 (frame8 L Z) = some (frame9 L Z) := by rfl

theorem chunk9 (L Z : List Bool) : run 100 (frame9 L Z) = some (frame10 L Z) := by rfl

theorem chunk10 (L Z : List Bool) : run 100 (frame10 L Z) = some (frame11 L Z) := by rfl

theorem chunk11 (L Z : List Bool) : run 100 (frame11 L Z) = some (frame12 L Z) := by rfl

theorem chunk12 (L Z : List Bool) : run 100 (frame12 L Z) = some (frame13 L Z) := by rfl

theorem chunk13 (L Z : List Bool) : run 100 (frame13 L Z) = some (frame14 L Z) := by rfl

theorem chunk14 (L Z : List Bool) : run 100 (frame14 L Z) = some (frame15 L Z) := by rfl

theorem chunk15 (L Z : List Bool) : run 100 (frame15 L Z) = some (frame16 L Z) := by rfl

theorem chunk16 (L Z : List Bool) : run 6 (frame16 L Z) = some (frame17 L Z) := by rfl

theorem toHighDigit (L Z : List Bool) : run 1606 (frame0 L Z) = some (frame17 L Z) := by

  have c1 := chunk0 L Z

  have c2 := run_join 100 100 c1 (chunk1 L Z)

  have c3 := run_join 200 100 c2 (chunk2 L Z)

  have c4 := run_join 300 100 c3 (chunk3 L Z)

  have c5 := run_join 400 100 c4 (chunk4 L Z)

  have c6 := run_join 500 100 c5 (chunk5 L Z)

  have c7 := run_join 600 100 c6 (chunk6 L Z)

  have c8 := run_join 700 100 c7 (chunk7 L Z)

  have c9 := run_join 800 100 c8 (chunk8 L Z)

  have c10 := run_join 900 100 c9 (chunk9 L Z)

  have c11 := run_join 1000 100 c10 (chunk10 L Z)

  have c12 := run_join 1100 100 c11 (chunk11 L Z)

  have c13 := run_join 1200 100 c12 (chunk12 L Z)

  have c14 := run_join 1300 100 c13 (chunk13 L Z)

  have c15 := run_join 1400 100 c14 (chunk14 L Z)

  have c16 := run_join 1500 100 c15 (chunk15 L Z)

  have c17 := run_join 1600 6 c16 (chunk16 L Z)

  exact c17

/- The final run of ones may have any length 3a+3. It is read by Lean's
parametric E-walk, and both exterior tapes are retained. Set L := [] for blank. -/
theorem phaseBranch (a : Nat) (L Z : List Bool) :
    run (1614 + 3*a) (frame0 (ones (3*a+2) ++ L) Z) =
      some ⟨.E, L, ones (3*a+4) ++ false :: (bits "111010100111111111111111101011110101010110" ++ Z)⟩ := by
  have h₁ := toHighDigit (ones (3*a+2) ++ L) Z
  have h₂ : run (8+3*a) (frame17 (ones (3*a+2) ++ L) Z) =
      some ⟨.E, L, ones (3*a+4) ++ false :: (bits "111010100111111111111111101011110101010110" ++ Z)⟩ := by
    exact highOnes (a := a) L (bits "111010100111111111111111101011110101010110" ++ Z)
  have h := run_join 1606 (8+3*a) h₁ h₂
  rw [show 1614 + 3*a = 1606 + (8+3*a) by omega]
  exact h

#print axioms phaseBranch

end T38215
