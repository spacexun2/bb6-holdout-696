import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_720 : rowOK 720 = true := by decide +kernel
theorem row_721 : rowOK 721 = true := by decide +kernel
theorem row_722 : rowOK 722 = true := by decide +kernel
theorem row_723 : rowOK 723 = true := by decide +kernel
theorem row_724 : rowOK 724 = true := by decide +kernel
theorem row_725 : rowOK 725 = true := by decide +kernel
theorem row_726 : rowOK 726 = true := by decide +kernel
theorem row_727 : rowOK 727 = true := by decide +kernel
theorem row_728 : rowOK 728 = true := by decide +kernel
theorem row_729 : rowOK 729 = true := by decide +kernel
theorem row_730 : rowOK 730 = true := by decide +kernel
theorem row_731 : rowOK 731 = true := by decide +kernel
theorem row_732 : rowOK 732 = true := by decide +kernel
theorem row_733 : rowOK 733 = true := by decide +kernel
theorem row_734 : rowOK 734 = true := by decide +kernel
theorem row_735 : rowOK 735 = true := by decide +kernel

theorem batch_45 : ([720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 732, 733, 734, 735].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_720, row_721, row_722, row_723, row_724, row_725, row_726, row_727, row_728, row_729, row_730, row_731, row_732, row_733, row_734, row_735]

end Holdout696.RightWindow143
