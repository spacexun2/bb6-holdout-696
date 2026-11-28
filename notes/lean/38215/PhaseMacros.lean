import Cleanup

namespace T38215

theorem walkEOnes (n : Nat) (L Y : List Bool) :
    run n ⟨.E, ones n ++ L, true :: Y⟩ =
      some ⟨.E, L, ones (n+1) ++ Y⟩ := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    change run n ⟨.E, ones n ++ L, true :: true :: Y⟩ =
      some ⟨.E, L, ones (n+2) ++ Y⟩
    rw [← replicate_snoc (n+1) true Y]
    exact ih (true :: Y)

/-- A high run of a+1 one-triples is turned into the next stage of order a.
L and Y are untouched. When L is blank, this is the next top-level root. -/
theorem highOnes (a : Nat) (L Y : List Bool) :
    run (8+3*a) ⟨.B, ones (3*a+2) ++ L, true :: false :: true :: Y⟩ =
      some ⟨.E, L, ones (3*a+4) ++ false :: Y⟩ := by
  have h₁ : run 5 ⟨.B, ones (3*a+2) ++ L, true :: false :: true :: Y⟩ =
      some ⟨.E, ones (3*a+3) ++ L, true :: false :: Y⟩ := rfl
  have h₂ := walkEOnes (3*a+3) L (false :: Y)
  rw [show 8+3*a = 5+(3*a+3) by omega]
  exact run_join 5 (3*a+3) h₁ h₂

/-- The E clock finds 011 rather than its zero guard. It can turn on the nearest
zero triple and use the same right call interface in the residual schedule. -/
theorem guardToResidual (k : Nat) (L W : List Bool) :
    run (17+3*k) ⟨.E, [true,true,false,false,false] ++ L, ones (3*k+4) ++ false :: W⟩ =
      some ⟨.A, true :: true :: (zeros (3*k+5) ++ true :: true :: true :: L), W⟩ := by
  have h₁ : run 7 ⟨.E, [true,true,false,false,false] ++ L, ones (3*k+4) ++ false :: W⟩ =
      some ⟨.A, true :: true :: L, false :: (ones (3*k+6) ++ false :: W)⟩ := rfl
  have h₂ := sweepA (3*k+5) (true :: true :: L) W
  rw [show 17+3*k = 7+(3*k+5+5) by omega]
  exact run_join 7 (3*k+5+5) h₁ h₂

#print axioms highOnes
#print axioms guardToResidual

end T38215

