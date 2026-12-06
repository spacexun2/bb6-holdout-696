import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1088 : rowOK 1088 = true := by decide +kernel
theorem row_1089 : rowOK 1089 = true := by decide +kernel
theorem row_1090 : rowOK 1090 = true := by decide +kernel
theorem row_1091 : rowOK 1091 = true := by decide +kernel
theorem row_1092 : rowOK 1092 = true := by decide +kernel
theorem row_1093 : rowOK 1093 = true := by decide +kernel
theorem row_1094 : rowOK 1094 = true := by decide +kernel
theorem row_1095 : rowOK 1095 = true := by decide +kernel
theorem row_1096 : rowOK 1096 = true := by decide +kernel
theorem row_1097 : rowOK 1097 = true := by decide +kernel
theorem row_1098 : rowOK 1098 = true := by decide +kernel
theorem row_1099 : rowOK 1099 = true := by decide +kernel
theorem row_1100 : rowOK 1100 = true := by decide +kernel
theorem row_1101 : rowOK 1101 = true := by decide +kernel
theorem row_1102 : rowOK 1102 = true := by decide +kernel
theorem row_1103 : rowOK 1103 = true := by decide +kernel

theorem batch_68 : ([1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1088, row_1089, row_1090, row_1091, row_1092, row_1093, row_1094, row_1095, row_1096, row_1097, row_1098, row_1099, row_1100, row_1101, row_1102, row_1103]

end Holdout696.RightWindow143
