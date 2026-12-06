import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_112 : rowOK 112 = true := by decide +kernel
theorem row_113 : rowOK 113 = true := by decide +kernel
theorem row_114 : rowOK 114 = true := by decide +kernel
theorem row_115 : rowOK 115 = true := by decide +kernel
theorem row_116 : rowOK 116 = true := by decide +kernel
theorem row_117 : rowOK 117 = true := by decide +kernel
theorem row_118 : rowOK 118 = true := by decide +kernel
theorem row_119 : rowOK 119 = true := by decide +kernel
theorem row_120 : rowOK 120 = true := by decide +kernel
theorem row_121 : rowOK 121 = true := by decide +kernel
theorem row_122 : rowOK 122 = true := by decide +kernel
theorem row_123 : rowOK 123 = true := by decide +kernel
theorem row_124 : rowOK 124 = true := by decide +kernel
theorem row_125 : rowOK 125 = true := by decide +kernel
theorem row_126 : rowOK 126 = true := by decide +kernel
theorem row_127 : rowOK 127 = true := by decide +kernel

theorem batch_7 : ([112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_112, row_113, row_114, row_115, row_116, row_117, row_118, row_119, row_120, row_121, row_122, row_123, row_124, row_125, row_126, row_127]

end Holdout696.RightWindow143
