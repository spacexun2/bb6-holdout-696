import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_16 : rowOK 16 = true := by decide +kernel
theorem row_17 : rowOK 17 = true := by decide +kernel
theorem row_18 : rowOK 18 = true := by decide +kernel
theorem row_19 : rowOK 19 = true := by decide +kernel
theorem row_20 : rowOK 20 = true := by decide +kernel
theorem row_21 : rowOK 21 = true := by decide +kernel
theorem row_22 : rowOK 22 = true := by decide +kernel
theorem row_23 : rowOK 23 = true := by decide +kernel
theorem row_24 : rowOK 24 = true := by decide +kernel
theorem row_25 : rowOK 25 = true := by decide +kernel
theorem row_26 : rowOK 26 = true := by decide +kernel
theorem row_27 : rowOK 27 = true := by decide +kernel
theorem row_28 : rowOK 28 = true := by decide +kernel
theorem row_29 : rowOK 29 = true := by decide +kernel
theorem row_30 : rowOK 30 = true := by decide +kernel
theorem row_31 : rowOK 31 = true := by decide +kernel

theorem batch_1 : ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_16, row_17, row_18, row_19, row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31]

end Holdout696.RightWindow143
