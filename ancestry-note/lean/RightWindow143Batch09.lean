import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_144 : rowOK 144 = true := by decide +kernel
theorem row_145 : rowOK 145 = true := by decide +kernel
theorem row_146 : rowOK 146 = true := by decide +kernel
theorem row_147 : rowOK 147 = true := by decide +kernel
theorem row_148 : rowOK 148 = true := by decide +kernel
theorem row_149 : rowOK 149 = true := by decide +kernel
theorem row_150 : rowOK 150 = true := by decide +kernel
theorem row_151 : rowOK 151 = true := by decide +kernel
theorem row_152 : rowOK 152 = true := by decide +kernel
theorem row_153 : rowOK 153 = true := by decide +kernel
theorem row_154 : rowOK 154 = true := by decide +kernel
theorem row_155 : rowOK 155 = true := by decide +kernel
theorem row_156 : rowOK 156 = true := by decide +kernel
theorem row_157 : rowOK 157 = true := by decide +kernel
theorem row_158 : rowOK 158 = true := by decide +kernel
theorem row_159 : rowOK 159 = true := by decide +kernel

theorem batch_9 : ([144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_144, row_145, row_146, row_147, row_148, row_149, row_150, row_151, row_152, row_153, row_154, row_155, row_156, row_157, row_158, row_159]

end Holdout696.RightWindow143
