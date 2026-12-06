import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_800 : rowOK 800 = true := by decide +kernel
theorem row_801 : rowOK 801 = true := by decide +kernel
theorem row_802 : rowOK 802 = true := by decide +kernel
theorem row_803 : rowOK 803 = true := by decide +kernel
theorem row_804 : rowOK 804 = true := by decide +kernel
theorem row_805 : rowOK 805 = true := by decide +kernel
theorem row_806 : rowOK 806 = true := by decide +kernel
theorem row_807 : rowOK 807 = true := by decide +kernel
theorem row_808 : rowOK 808 = true := by decide +kernel
theorem row_809 : rowOK 809 = true := by decide +kernel
theorem row_810 : rowOK 810 = true := by decide +kernel
theorem row_811 : rowOK 811 = true := by decide +kernel
theorem row_812 : rowOK 812 = true := by decide +kernel
theorem row_813 : rowOK 813 = true := by decide +kernel
theorem row_814 : rowOK 814 = true := by decide +kernel
theorem row_815 : rowOK 815 = true := by decide +kernel

theorem batch_50 : ([800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_800, row_801, row_802, row_803, row_804, row_805, row_806, row_807, row_808, row_809, row_810, row_811, row_812, row_813, row_814, row_815]

end Holdout696.RightWindow143
