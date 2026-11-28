import TapeShape
import WideChecked

namespace Holdout696.Wide

def blankForSeed : Config := ⟨[], [], .a, 0, 0⟩

theorem shape_on_blank {n : Nat} {c : Config}
    (hr : run n blankForSeed = some c) : rightShape c := by
  apply run_right_shape _ hr
  simp [rightShape, blankForSeed]

/-- This is the exact extra fact needed to connect the raw blank prefix to
    the wide-window certificate. It does not certify the finite prefix itself. -/
theorem wide_seed_from_reads {c : Config}
    (shape : rightShape c) (left : c.head < c.rightRecord-118)
    (reads : ∀ j : Nat, j < 119 →
      c.right.getD ((c.rightRecord-118-c.head).toNat+j) false =
        (word data 0).getD j false) :
    outside data 0 c := by
  have hlen : (word data 0).length = 119 := (certified119 0 (by decide)).1
  have hpos : c.rightRecord - (word data 0).length + 1 = c.rightRecord - 118 := by
    rw [hlen]
    omega
  have hleft : c.head < c.rightRecord - (word data 0).length + 1 := by rwa [hpos]
  have hp : 0 < (word data 0).length := by rw [hlen]; decide
  have hreads : ∀ j : Nat, j < (word data 0).length →
      c.right.getD ((c.rightRecord-(word data 0).length+1-c.head).toNat+j) false =
        (word data 0).getD j false := by
    rw [hpos, hlen]
    exact reads
  have hs := outside_word_from_cells shape hp hleft hreads
  rw [hpos] at hs
  exact ⟨left,hs⟩

#print axioms shape_on_blank
#print axioms wide_seed_from_reads

end Holdout696.Wide

