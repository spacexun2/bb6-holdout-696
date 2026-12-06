import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_224 : rowOK 224 = true := by decide +kernel
theorem row_225 : rowOK 225 = true := by decide +kernel
theorem row_226 : rowOK 226 = true := by decide +kernel
theorem row_227 : rowOK 227 = true := by decide +kernel
theorem row_228 : rowOK 228 = true := by decide +kernel
theorem row_229 : rowOK 229 = true := by decide +kernel
theorem row_230 : rowOK 230 = true := by decide +kernel
theorem row_231 : rowOK 231 = true := by decide +kernel
theorem row_232 : rowOK 232 = true := by decide +kernel
theorem row_233 : rowOK 233 = true := by decide +kernel
theorem row_234 : rowOK 234 = true := by decide +kernel
theorem row_235 : rowOK 235 = true := by decide +kernel
theorem row_236 : rowOK 236 = true := by decide +kernel
theorem row_237 : rowOK 237 = true := by decide +kernel
theorem row_238 : rowOK 238 = true := by decide +kernel
theorem row_239 : rowOK 239 = true := by decide +kernel

theorem batch_14 : ([224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_224, row_225, row_226, row_227, row_228, row_229, row_230, row_231, row_232, row_233, row_234, row_235, row_236, row_237, row_238, row_239]

end Holdout696.RightWindow143
