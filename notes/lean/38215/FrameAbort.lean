import Branch

namespace T38215

/-- The H frame reaches its inner child without reading W. -/
theorem enterH21 (L W : List Bool) :
    run 21 ⟨.A, bits "11000" ++ L, bits "1011110" ++ W⟩ =
      some ⟨.A, bits "110001110111" ++ L, W⟩ := by
  rfl

/-- Any inner B exit with this emitted prefix is absorbed by the H parent. -/
theorem absorbH44 (L Z : List Bool) :
    run 44 ⟨.B, bits "110111" ++ L, bits "111101110" ++ Z⟩ =
      some ⟨.E, L, bits "111101111101010" ++ Z⟩ := by
  rfl

/-- The later outer child has a first B exit in the finite prefix replay. -/
theorem exitAfterH32 (L Z : List Bool) :
    run 32 ⟨.A, bits "11000" ++ L, bits "1011101010" ++ Z⟩ =
      some ⟨.B, tail L, headBit L :: (bits "111011100110010" ++ Z)⟩ := by
  rfl

#print axioms enterH21
#print axioms absorbH44
#print axioms exitAfterH32

end T38215

