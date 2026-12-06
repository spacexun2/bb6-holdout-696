import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_0 : rowOK 0 = true := by decide +kernel
theorem row_1 : rowOK 1 = true := by decide +kernel
theorem row_2 : rowOK 2 = true := by decide +kernel
theorem row_3 : rowOK 3 = true := by decide +kernel
theorem row_4 : rowOK 4 = true := by decide +kernel
theorem row_5 : rowOK 5 = true := by decide +kernel
theorem row_6 : rowOK 6 = true := by decide +kernel
theorem row_7 : rowOK 7 = true := by decide +kernel
theorem row_8 : rowOK 8 = true := by decide +kernel
theorem row_9 : rowOK 9 = true := by decide +kernel
theorem row_10 : rowOK 10 = true := by decide +kernel
theorem row_11 : rowOK 11 = true := by decide +kernel
theorem row_12 : rowOK 12 = true := by decide +kernel
theorem row_13 : rowOK 13 = true := by decide +kernel
theorem row_14 : rowOK 14 = true := by decide +kernel
theorem row_15 : rowOK 15 = true := by decide +kernel

theorem batch_0 : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15]

end Holdout696.RightWindow143
