import RightCycle

namespace Holdout696.RouteC

/-- Single shallow blip for any right suffix and any translated fresh left cell. -/
theorem blip (cut : Int) (tail exterior : List Bool) :
    run 3 (place cut (false :: exterior) ⟨[], false :: false :: tail, .a, 0⟩) =
      some (returnAt cut (false :: exterior) ⟨true :: true :: tail, .a, 1⟩) := by
  exact visit_frame (fuel := 3) rfl cut (false :: exterior)

/-- The first contact of the new `1011` atom reads 1 in F and returns to B. -/
theorem first_contact (left tail : List Bool) :
    run 2 ⟨left, true :: false :: true :: true :: tail, .b, 0, 8⟩ =
        some ⟨false :: false :: left, true :: true :: tail, .f, 2, 8⟩ ∧
      run 3 ⟨left, true :: false :: true :: true :: tail, .b, 0, 8⟩ =
        some ⟨false :: false :: false :: left, true :: tail, .b, 3, 8⟩ :=
  ⟨rfl, rfl⟩

/-- A trailing 00 at the displayed positions makes the immediate second contact halt. -/
theorem second_contact_halts (left tail : List Bool) :
    (run 5 ⟨left, true :: false :: true :: true :: false :: false :: tail, .b, 0, 8⟩).bind step =
      none := rfl

def initial (tape : List Bool) : Config := ⟨[], tape, .a, 0, 0⟩

def view (width : Nat) (c : Config) : Int × State × List Bool :=
  (c.head, c.state, (c.right ++ List.replicate width false).take width)

set_option maxRecDepth 10000 in
theorem blank_witness :
    (run 36 (initial [])).map (view 12) = some (-4, .a, bits "011110111100") ∧
    (run 67 (initial [])).map (view 12) = some (-5, .a, bits "001011010111") ∧
    (run 70 (initial [])).map (view 12) = some (-6, .a, bits "011101101011") ∧
    (run 82 (initial [])).map (view 1) = some (4, .f, [true]) := by decide

set_option maxRecDepth 10000 in
theorem synthetic_witness :
    (run 56 (initial (bits "0111101111011100"))).map (view 1) = some (8, .f, [true]) ∧
    (run 59 (initial (bits "0111101111011100"))).map (view 1) = some (11, .f, [false]) ∧
    run 60 (initial (bits "0111101111011100")) = none := by decide

#print axioms blip
#print axioms first_contact
#print axioms second_contact_halts
#print axioms blank_witness
#print axioms synthetic_witness

end Holdout696.RouteC
