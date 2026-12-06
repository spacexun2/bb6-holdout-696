import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_128 : rowOK 128 = true := by decide +kernel
theorem row_129 : rowOK 129 = true := by decide +kernel
theorem row_130 : rowOK 130 = true := by decide +kernel
theorem row_131 : rowOK 131 = true := by decide +kernel
theorem row_132 : rowOK 132 = true := by decide +kernel
theorem row_133 : rowOK 133 = true := by decide +kernel
theorem row_134 : rowOK 134 = true := by decide +kernel
theorem row_135 : rowOK 135 = true := by decide +kernel
theorem row_136 : rowOK 136 = true := by decide +kernel
theorem row_137 : rowOK 137 = true := by decide +kernel
theorem row_138 : rowOK 138 = true := by decide +kernel
theorem row_139 : rowOK 139 = true := by decide +kernel
theorem row_140 : rowOK 140 = true := by decide +kernel
theorem row_141 : rowOK 141 = true := by decide +kernel
theorem row_142 : rowOK 142 = true := by decide +kernel
theorem row_143 : rowOK 143 = true := by decide +kernel

theorem batch_8 : ([128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_128, row_129, row_130, row_131, row_132, row_133, row_134, row_135, row_136, row_137, row_138, row_139, row_140, row_141, row_142, row_143]

end Holdout696.RightWindow143
