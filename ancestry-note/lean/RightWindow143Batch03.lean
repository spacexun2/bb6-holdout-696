import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_48 : rowOK 48 = true := by decide +kernel
theorem row_49 : rowOK 49 = true := by decide +kernel
theorem row_50 : rowOK 50 = true := by decide +kernel
theorem row_51 : rowOK 51 = true := by decide +kernel
theorem row_52 : rowOK 52 = true := by decide +kernel
theorem row_53 : rowOK 53 = true := by decide +kernel
theorem row_54 : rowOK 54 = true := by decide +kernel
theorem row_55 : rowOK 55 = true := by decide +kernel
theorem row_56 : rowOK 56 = true := by decide +kernel
theorem row_57 : rowOK 57 = true := by decide +kernel
theorem row_58 : rowOK 58 = true := by decide +kernel
theorem row_59 : rowOK 59 = true := by decide +kernel
theorem row_60 : rowOK 60 = true := by decide +kernel
theorem row_61 : rowOK 61 = true := by decide +kernel
theorem row_62 : rowOK 62 = true := by decide +kernel
theorem row_63 : rowOK 63 = true := by decide +kernel

theorem batch_3 : ([48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63]

end Holdout696.RightWindow143
