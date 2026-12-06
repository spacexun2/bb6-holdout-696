import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_176 : rowOK 176 = true := by decide +kernel
theorem row_177 : rowOK 177 = true := by decide +kernel
theorem row_178 : rowOK 178 = true := by decide +kernel
theorem row_179 : rowOK 179 = true := by decide +kernel
theorem row_180 : rowOK 180 = true := by decide +kernel
theorem row_181 : rowOK 181 = true := by decide +kernel
theorem row_182 : rowOK 182 = true := by decide +kernel
theorem row_183 : rowOK 183 = true := by decide +kernel
theorem row_184 : rowOK 184 = true := by decide +kernel
theorem row_185 : rowOK 185 = true := by decide +kernel
theorem row_186 : rowOK 186 = true := by decide +kernel
theorem row_187 : rowOK 187 = true := by decide +kernel
theorem row_188 : rowOK 188 = true := by decide +kernel
theorem row_189 : rowOK 189 = true := by decide +kernel
theorem row_190 : rowOK 190 = true := by decide +kernel
theorem row_191 : rowOK 191 = true := by decide +kernel

theorem batch_11 : ([176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_176, row_177, row_178, row_179, row_180, row_181, row_182, row_183, row_184, row_185, row_186, row_187, row_188, row_189, row_190, row_191]

end Holdout696.RightWindow143
