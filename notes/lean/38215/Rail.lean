import FrameAbort

namespace T38215

def copies (word : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => word ++ copies word n

theorem copySnoc (word : List Bool) (n : Nat) (tailWord : List Bool) :
    copies word n ++ (word ++ tailWord) = copies word (n+1) ++ tailWord := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies, List.append_assoc]
    rw [ih]
    simp only [copies, List.append_assoc]

theorem railOpen (L Z : List Bool) :
    run 19 ⟨.A, bits "11000" ++ L, bits "101100" ++ Z⟩ =
      some ⟨.A, bits "1101110111" ++ L, false :: Z⟩ := by rfl

theorem railStep (L Z : List Bool) :
    run 6 ⟨.A, L, bits "0110" ++ Z⟩ =
      some ⟨.A, bits "1101" ++ L, Z⟩ := by rfl

theorem railScan (j : Nat) (L Z : List Bool) :
    run (6*j) ⟨.A, L, false :: (copies (bits "1100") j ++ Z)⟩ =
      some ⟨.A, copies (bits "1101") j ++ L, false :: Z⟩ := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    have a : run 6 ⟨.A, L, false :: (copies (bits "1100") (j+1) ++ Z)⟩ =
        some ⟨.A, bits "1101" ++ L, false :: (copies (bits "1100") j ++ Z)⟩ := by
      exact railStep L (false :: (copies (bits "1100") j ++ Z))
    have h := run_join 6 (6*j) a (ih (bits "1101" ++ L))
    rw [copySnoc] at h
    rw [show 6*(j+1) = 6 + 6*j by omega]
    exact h

theorem railStack (j : Nat) (L : List Bool) :
    copies (bits "1101") j ++ (bits "1101110111" ++ L) =
      bits "110" ++ (copies (bits "1110") j ++ (bits "1110111" ++ L)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (bits "1101" ++ copies (bits "1101") j) ++ (bits "1101110111" ++ L) = _
    rw [List.append_assoc, ih]
    rfl

theorem railPivot (L Z : List Bool) :
    run 5 ⟨.A, bits "110" ++ L, false :: false :: Z⟩ =
      some ⟨.B, L, bits "01110" ++ Z⟩ := by rfl

theorem railWalk (j : Nat) (L Z : List Bool) :
    run (4*j) ⟨.B, copies (bits "1110") j ++ L, false :: Z⟩ =
      some ⟨.B, L, false :: (copies (bits "1110") j ++ Z)⟩ := by
  induction j generalizing Z with
  | zero => rfl
  | succ j ih =>
    have a : run 4 ⟨.B, copies (bits "1110") (j+1) ++ L, false :: Z⟩ =
        some ⟨.B, copies (bits "1110") j ++ L, false :: (bits "1110" ++ Z)⟩ := by
      rfl
    have h := run_join 4 (4*j) a (ih (bits "1110" ++ Z))
    rw [copySnoc] at h
    rw [show 4*(j+1) = 4 + 4*j by omega]
    exact h

theorem railLast (L Z : List Bool) :
    run 4 ⟨.B, bits "111" ++ L, false :: Z⟩ =
      some ⟨.B, tail L, headBit L :: (bits "1110" ++ Z)⟩ := by rfl

/-- The unbounded nested prefix terminates in B before inspecting the external cell. -/
theorem railAbort (j : Nat) (L Z : List Bool) :
    run (32+10*j) ⟨.A, bits "11000" ++ L,
        bits "101100" ++ (copies (bits "1100") j ++ false :: Z)⟩ =
      some ⟨.B, tail L, headBit L :: (copies (bits "1110") (j+3) ++ Z)⟩ := by
  have h₁ := railOpen L (copies (bits "1100") j ++ false :: Z)
  have h₂ := railScan j (bits "1101110111" ++ L) (false :: Z)
  rw [railStack] at h₂
  have h₃ := railPivot (copies (bits "1110") j ++ (bits "1110111" ++ L)) Z
  have h₄ : run (4*(j+1)) ⟨.B, copies (bits "1110") j ++ (bits "1110111" ++ L),
      bits "01110" ++ Z⟩ =
    some ⟨.B, bits "111" ++ L, false :: (copies (bits "1110") (j+2) ++ Z)⟩ := by
    have shape : copies (bits "1110") (j+1) ++ (bits "111" ++ L) =
        copies (bits "1110") j ++ (bits "1110111" ++ L) := by
      rw [← copySnoc]
      rfl
    rw [← shape]
    have t := railWalk (j+1) (bits "111" ++ L) (bits "1110" ++ Z)
    rw [copySnoc] at t
    exact t
  have h₅ := railLast L (copies (bits "1110") (j+2) ++ Z)
  have ab := run_join 19 (6*j) h₁ h₂
  have abc := run_join (19+6*j) 5 ab h₃
  have abcd := run_join (19+6*j+5) (4*(j+1)) abc h₄
  have abcde := run_join (19+6*j+5+4*(j+1)) 4 abcd h₅
  rw [show 32+10*j = 19+6*j+5+4*(j+1)+4 by omega]
  exact abcde

/-- The non-return of the inner child is a normal return of the H frame. -/
theorem hRailReturn (j : Nat) (L Z : List Bool) :
    run (97+10*j) ⟨.A, bits "11000" ++ L,
        bits "1011110" ++ (bits "101100" ++ (copies (bits "1100") j ++ false :: Z))⟩ =
      some ⟨.E, L, bits "111101111101010" ++ (copies (bits "1110") (j+1) ++ Z)⟩ := by
  have a := enterH21 L (bits "101100" ++ (copies (bits "1100") j ++ false :: Z))
  have b := railAbort j (bits "1110111" ++ L) Z
  have c := absorbH44 L (copies (bits "1110") (j+1) ++ Z)
  have ab := run_join 21 (32+10*j) a b
  have abc := run_join (21+ (32+10*j)) 44 ab c
  rw [show 97+10*j = 21+(32+10*j)+44 by omega]
  exact abc

#print axioms railAbort
#print axioms hRailReturn

end T38215

