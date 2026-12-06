import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_160 : rowOK 160 = true := by decide +kernel
theorem row_161 : rowOK 161 = true := by decide +kernel
theorem row_162 : rowOK 162 = true := by decide +kernel
theorem row_163 : rowOK 163 = true := by decide +kernel
theorem row_164 : rowOK 164 = true := by decide +kernel
theorem row_165 : rowOK 165 = true := by decide +kernel
theorem row_166 : rowOK 166 = true := by decide +kernel
theorem row_167 : rowOK 167 = true := by decide +kernel
theorem row_168 : rowOK 168 = true := by decide +kernel
theorem row_169 : rowOK 169 = true := by decide +kernel
theorem row_170 : rowOK 170 = true := by decide +kernel
theorem row_171 : rowOK 171 = true := by decide +kernel
theorem row_172 : rowOK 172 = true := by decide +kernel
theorem row_173 : rowOK 173 = true := by decide +kernel
theorem row_174 : rowOK 174 = true := by decide +kernel
theorem row_175 : rowOK 175 = true := by decide +kernel

theorem batch_10 : ([160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_160, row_161, row_162, row_163, row_164, row_165, row_166, row_167, row_168, row_169, row_170, row_171, row_172, row_173, row_174, row_175]

end Holdout696.RightWindow143
