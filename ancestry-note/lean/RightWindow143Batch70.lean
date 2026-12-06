import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1120 : rowOK 1120 = true := by decide +kernel
theorem row_1121 : rowOK 1121 = true := by decide +kernel
theorem row_1122 : rowOK 1122 = true := by decide +kernel
theorem row_1123 : rowOK 1123 = true := by decide +kernel
theorem row_1124 : rowOK 1124 = true := by decide +kernel
theorem row_1125 : rowOK 1125 = true := by decide +kernel
theorem row_1126 : rowOK 1126 = true := by decide +kernel
theorem row_1127 : rowOK 1127 = true := by decide +kernel
theorem row_1128 : rowOK 1128 = true := by decide +kernel
theorem row_1129 : rowOK 1129 = true := by decide +kernel
theorem row_1130 : rowOK 1130 = true := by decide +kernel
theorem row_1131 : rowOK 1131 = true := by decide +kernel
theorem row_1132 : rowOK 1132 = true := by decide +kernel
theorem row_1133 : rowOK 1133 = true := by decide +kernel
theorem row_1134 : rowOK 1134 = true := by decide +kernel
theorem row_1135 : rowOK 1135 = true := by decide +kernel

theorem batch_70 : ([1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1120, row_1121, row_1122, row_1123, row_1124, row_1125, row_1126, row_1127, row_1128, row_1129, row_1130, row_1131, row_1132, row_1133, row_1134, row_1135]

end Holdout696.RightWindow143
