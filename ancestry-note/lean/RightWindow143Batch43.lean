import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_688 : rowOK 688 = true := by decide +kernel
theorem row_689 : rowOK 689 = true := by decide +kernel
theorem row_690 : rowOK 690 = true := by decide +kernel
theorem row_691 : rowOK 691 = true := by decide +kernel
theorem row_692 : rowOK 692 = true := by decide +kernel
theorem row_693 : rowOK 693 = true := by decide +kernel
theorem row_694 : rowOK 694 = true := by decide +kernel
theorem row_695 : rowOK 695 = true := by decide +kernel
theorem row_696 : rowOK 696 = true := by decide +kernel
theorem row_697 : rowOK 697 = true := by decide +kernel
theorem row_698 : rowOK 698 = true := by decide +kernel
theorem row_699 : rowOK 699 = true := by decide +kernel
theorem row_700 : rowOK 700 = true := by decide +kernel
theorem row_701 : rowOK 701 = true := by decide +kernel
theorem row_702 : rowOK 702 = true := by decide +kernel
theorem row_703 : rowOK 703 = true := by decide +kernel

theorem batch_43 : ([688, 689, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_688, row_689, row_690, row_691, row_692, row_693, row_694, row_695, row_696, row_697, row_698, row_699, row_700, row_701, row_702, row_703]

end Holdout696.RightWindow143
