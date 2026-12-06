import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_704 : rowOK 704 = true := by decide +kernel
theorem row_705 : rowOK 705 = true := by decide +kernel
theorem row_706 : rowOK 706 = true := by decide +kernel
theorem row_707 : rowOK 707 = true := by decide +kernel
theorem row_708 : rowOK 708 = true := by decide +kernel
theorem row_709 : rowOK 709 = true := by decide +kernel
theorem row_710 : rowOK 710 = true := by decide +kernel
theorem row_711 : rowOK 711 = true := by decide +kernel
theorem row_712 : rowOK 712 = true := by decide +kernel
theorem row_713 : rowOK 713 = true := by decide +kernel
theorem row_714 : rowOK 714 = true := by decide +kernel
theorem row_715 : rowOK 715 = true := by decide +kernel
theorem row_716 : rowOK 716 = true := by decide +kernel
theorem row_717 : rowOK 717 = true := by decide +kernel
theorem row_718 : rowOK 718 = true := by decide +kernel
theorem row_719 : rowOK 719 = true := by decide +kernel

theorem batch_44 : ([704, 705, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_704, row_705, row_706, row_707, row_708, row_709, row_710, row_711, row_712, row_713, row_714, row_715, row_716, row_717, row_718, row_719]

end Holdout696.RightWindow143
