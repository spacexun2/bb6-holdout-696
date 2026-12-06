import LateAnchorPrefix
import LateAnchorData
import LateAnchorReplay

namespace Holdout696.LateAnchor

open AnchorTrips TripTransducer

set_option maxRecDepth 40000

/-- Exactly the 4,203 cells from -4059 through 143, in increasing coordinates. -/
def tape4059 : List Bool := f4059.cells

theorem tape4059_length : tape4059.length = 4203 := by
  change ((List.range 4203).map _).length = 4203
  simp

theorem blank_to_4059 : TripPath 4059 9224817 (tapeKey Wide.blankForSeed) f4059.key :=
  blankTo2117.append from2117

/-- The exact raw configuration at the 4,059th fresh return on the blank run. -/
theorem blank_run_exact : run 9224817 Wide.blankForSeed =
    some ⟨[], tape4059, .a, -4059, 143⟩ := by
  obtain ⟨c, hr, key, left⟩ := blank_to_4059.lift rfl rfl
  have state : c.state = .a := congrArg TapeKey.state key
  have head : c.head = -4059 := congrArg TapeKey.head key
  have record : c.rightRecord = 143 := congrArg TapeKey.record key
  have shape := Wide.shape_on_blank hr
  have size : c.right.length = 4203 := by
    have hlen := shape.2.2 (by omega)
    omega
  have right : c.right = tape4059 := by
    apply List.ext_get
    · rw [size, tape4059_length]
    · intro j hc ht
      have reads := reads_eq (congrArg TapeKey.right key) j
      change c.right.getD j false = tape4059.getD j false at reads
      simpa [List.getD, List.getElem?_eq_getElem hc, List.getElem?_eq_getElem ht] using reads
  have exactConfig : c = ⟨[], tape4059, .a, -4059, 143⟩ := by cases c; simp_all
  simpa only [exactConfig] using hr

def anchor4059 : Config := ⟨[], tape4059, .a, -4059, 143⟩

theorem anchor4059_A0 : anchor4059.state = .a ∧ anchor4059.right.headD false = false := by
  constructor
  · rfl
  · rfl

/-- This includes the blank tails at every integer coordinate. In particular
    no visited record or right-window bound is needed in the read function. -/
theorem anchor4059_all_cells (p : Int) :
    Anchor119.readCell anchor4059 p =
      if (-4059 : Int) ≤ p ∧ p ≤ 143 then tape4059.getD (p + 4059).toNat false else false := by
  by_cases hleft : p < (-4059 : Int)
  · have h : ¬ ((-4059 : Int) ≤ p ∧ p ≤ 143) := by omega
    simp [Anchor119.readCell, anchor4059, hleft, h]
  · by_cases hright : p ≤ 143
    · have h : (-4059 : Int) ≤ p ∧ p ≤ 143 := by omega
      simp [Anchor119.readCell, anchor4059, hleft, h, Int.sub_eq_add_neg]
    · have h : ¬ ((-4059 : Int) ≤ p ∧ p ≤ 143) := by omega
      have outside : tape4059.length ≤ (p + 4059).toNat := by
        rw [tape4059_length]
        omega
      simp [Anchor119.readCell, anchor4059, hleft, h, Int.sub_eq_add_neg, List.getD,
        List.getElem?_eq_none outside]

theorem blank_anchor4059 :
    run 9224817 Wide.blankForSeed = some anchor4059 ∧
    anchor4059.state = .a ∧ anchor4059.right.headD false = false ∧
    anchor4059.head = -4059 ∧ anchor4059.rightRecord = 143 ∧
    (∀ p : Int, Anchor119.readCell anchor4059 p =
      if (-4059 : Int) ≤ p ∧ p ≤ 143 then tape4059.getD (p + 4059).toNat false else false) :=
  ⟨blank_run_exact, anchor4059_A0.1, anchor4059_A0.2, rfl, rfl, anchor4059_all_cells⟩

#print axioms blank_to_4059
#print axioms blank_run_exact
#print axioms blank_anchor4059

end Holdout696.LateAnchor
