import ProducerDonorBatch0
import ProducerDonorBatch1
import ProducerDonorBatch2
import ProducerDonorBatch3

namespace Holdout696.Ancestry

theorem donor_slice : donorExit.suffix.drop 2 = new244 := by decide +kernel

private theorem followed_by {start middle finish : Config} {a b : Nat}
    (first : run a start = some middle) (second : run b middle = some finish) :
    run (a + b) start = some finish := by
  rw [run_add, first]
  exact second

/-- Twelve inside traces and one first exit, replayed against raw steps.
    The authentic blank provenance of the initial donor is checked separately. -/
theorem donor_raw (cut : Int) (l : List Bool) :
    run 793 (place cut l at0) = some (returnAt cut l donorExit) := by
  change run (64 + (64 + (64 + (64 + (64 + (64 + (64 + (64 + (64 + (64 + (64 + (64 + (25))))))))))))) (place cut l at0) = _
  apply followed_by (stay_frame part0 cut l)
  apply followed_by (stay_frame part1 cut l)
  apply followed_by (stay_frame part2 cut l)
  apply followed_by (stay_frame part3 cut l)
  apply followed_by (stay_frame part4 cut l)
  apply followed_by (stay_frame part5 cut l)
  apply followed_by (stay_frame part6 cut l)
  apply followed_by (stay_frame part7 cut l)
  apply followed_by (stay_frame part8 cut l)
  apply followed_by (stay_frame part9 cut l)
  apply followed_by (stay_frame part10 cut l)
  apply followed_by (stay_frame part11 cut l)
  exact visit_frame lastPart cut l

#print axioms donor_slice
#print axioms donor_raw

end Holdout696.Ancestry
