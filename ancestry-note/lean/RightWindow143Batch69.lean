import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1104 : rowOK 1104 = true := by decide +kernel
theorem row_1105 : rowOK 1105 = true := by decide +kernel
theorem row_1106 : rowOK 1106 = true := by decide +kernel
theorem row_1107 : rowOK 1107 = true := by decide +kernel
theorem row_1108 : rowOK 1108 = true := by decide +kernel
theorem row_1109 : rowOK 1109 = true := by decide +kernel
theorem row_1110 : rowOK 1110 = true := by decide +kernel
theorem row_1111 : rowOK 1111 = true := by decide +kernel
theorem row_1112 : rowOK 1112 = true := by decide +kernel
theorem row_1113 : rowOK 1113 = true := by decide +kernel
theorem row_1114 : rowOK 1114 = true := by decide +kernel
theorem row_1115 : rowOK 1115 = true := by decide +kernel
theorem row_1116 : rowOK 1116 = true := by decide +kernel
theorem row_1117 : rowOK 1117 = true := by decide +kernel
theorem row_1118 : rowOK 1118 = true := by decide +kernel
theorem row_1119 : rowOK 1119 = true := by decide +kernel

theorem batch_69 : ([1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1104, row_1105, row_1106, row_1107, row_1108, row_1109, row_1110, row_1111, row_1112, row_1113, row_1114, row_1115, row_1116, row_1117, row_1118, row_1119]

end Holdout696.RightWindow143
