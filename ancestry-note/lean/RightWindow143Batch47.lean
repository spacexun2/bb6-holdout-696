import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_752 : rowOK 752 = true := by decide +kernel
theorem row_753 : rowOK 753 = true := by decide +kernel
theorem row_754 : rowOK 754 = true := by decide +kernel
theorem row_755 : rowOK 755 = true := by decide +kernel
theorem row_756 : rowOK 756 = true := by decide +kernel
theorem row_757 : rowOK 757 = true := by decide +kernel
theorem row_758 : rowOK 758 = true := by decide +kernel
theorem row_759 : rowOK 759 = true := by decide +kernel
theorem row_760 : rowOK 760 = true := by decide +kernel
theorem row_761 : rowOK 761 = true := by decide +kernel
theorem row_762 : rowOK 762 = true := by decide +kernel
theorem row_763 : rowOK 763 = true := by decide +kernel
theorem row_764 : rowOK 764 = true := by decide +kernel
theorem row_765 : rowOK 765 = true := by decide +kernel
theorem row_766 : rowOK 766 = true := by decide +kernel
theorem row_767 : rowOK 767 = true := by decide +kernel

theorem batch_47 : ([752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_752, row_753, row_754, row_755, row_756, row_757, row_758, row_759, row_760, row_761, row_762, row_763, row_764, row_765, row_766, row_767]

end Holdout696.RightWindow143
