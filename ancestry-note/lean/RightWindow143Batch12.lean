import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_192 : rowOK 192 = true := by decide +kernel
theorem row_193 : rowOK 193 = true := by decide +kernel
theorem row_194 : rowOK 194 = true := by decide +kernel
theorem row_195 : rowOK 195 = true := by decide +kernel
theorem row_196 : rowOK 196 = true := by decide +kernel
theorem row_197 : rowOK 197 = true := by decide +kernel
theorem row_198 : rowOK 198 = true := by decide +kernel
theorem row_199 : rowOK 199 = true := by decide +kernel
theorem row_200 : rowOK 200 = true := by decide +kernel
theorem row_201 : rowOK 201 = true := by decide +kernel
theorem row_202 : rowOK 202 = true := by decide +kernel
theorem row_203 : rowOK 203 = true := by decide +kernel
theorem row_204 : rowOK 204 = true := by decide +kernel
theorem row_205 : rowOK 205 = true := by decide +kernel
theorem row_206 : rowOK 206 = true := by decide +kernel
theorem row_207 : rowOK 207 = true := by decide +kernel

theorem batch_12 : ([192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_192, row_193, row_194, row_195, row_196, row_197, row_198, row_199, row_200, row_201, row_202, row_203, row_204, row_205, row_206, row_207]

end Holdout696.RightWindow143
