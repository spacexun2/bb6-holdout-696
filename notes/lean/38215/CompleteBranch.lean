import Rail

namespace T38215

def low25 := bits "111000000111111000000000"
def low26 := bits "000111000111111000000000"
def low27 := bits "111111000111111000000000"

theorem advance25 (L W : List Bool) :
    run 19 ⟨.E, low25 ++ L, bits "11110" ++ W⟩ =
      some ⟨.A, bits "11000" ++ (low26 ++ L), W⟩ := by rfl

theorem advance26 (L W : List Bool) :
    run 13 ⟨.E, low26 ++ L, bits "11110" ++ W⟩ =
      some ⟨.A, bits "11000" ++ (low27 ++ L), W⟩ := by rfl

theorem return11 (L W : List Bool) :
    run 25 ⟨.A, bits "11000" ++ L, bits "11" ++ W⟩ =
      some ⟨.E, L, bits "1111010" ++ W⟩ := by rfl

/-- A complete first-interruption class. The low bank begins at 25; the next
two calls return, and the third exits. d is one less than the rail depth.
At a blank exterior (L = []), the final E configuration is a new root. -/
theorem phaseFromH (a d : Nat) (L Z : List Bool) :
    run (1810 + 10*d + 3*a)
      ⟨.A, bits "11000" ++ (low25 ++ (ones (3*a+3) ++ L)),
        bits "1011110" ++ (bits "101100" ++ (copies (bits "1100") (d+1) ++ false :: Z))⟩ =
      some ⟨.E, L, ones (3*a+4) ++ false ::
        (bits "111010100111111111111111101011110101010110" ++
          (bits "110" ++ (copies (bits "1110") d ++ Z)))⟩ := by
  let high := ones (3*a+3) ++ L
  let rest := copies (bits "1110") (d+2) ++ Z
  let tailWord := bits "110" ++ (copies (bits "1110") d ++ Z)
  have h1 := hRailReturn (d+1) (low25 ++ high) Z
  have h2 := advance25 high (bits "1111101010" ++ rest)
  have h3 := return11 (low26 ++ high) (bits "11101010" ++ rest)
  have h4 := advance26 high (bits "1011101010" ++ rest)
  have h5 := exitAfterH32 (low27 ++ high) rest
  have h6 := phaseBranch a L tailWord
  have h12 := run_join (97+10*(d+1)) 19 h1 h2
  have h123 := run_join ((97+10*(d+1))+19) 25 h12 h3
  have h1234 := run_join ((97+10*(d+1))+19+25) 13 h123 h4
  have h12345 := run_join ((97+10*(d+1))+19+25+13) 32 h1234 h5
  have h123456 := run_join ((97+10*(d+1))+19+25+13+32) (1614+3*a) h12345 h6
  rw [show 1810 + 10*d + 3*a = ((97+10*(d+1))+19+25+13+32)+(1614+3*a) by omega]
  exact h123456

#print axioms phaseFromH

end T38215

