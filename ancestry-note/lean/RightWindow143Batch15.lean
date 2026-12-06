import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_240 : rowOK 240 = true := by decide +kernel
theorem row_241 : rowOK 241 = true := by decide +kernel
theorem row_242 : rowOK 242 = true := by decide +kernel
theorem row_243 : rowOK 243 = true := by decide +kernel
theorem row_244 : rowOK 244 = true := by decide +kernel
theorem row_245 : rowOK 245 = true := by decide +kernel
theorem row_246 : rowOK 246 = true := by decide +kernel
theorem row_247 : rowOK 247 = true := by decide +kernel
theorem row_248 : rowOK 248 = true := by decide +kernel
theorem row_249 : rowOK 249 = true := by decide +kernel
theorem row_250 : rowOK 250 = true := by decide +kernel
theorem row_251 : rowOK 251 = true := by decide +kernel
theorem row_252 : rowOK 252 = true := by decide +kernel
theorem row_253 : rowOK 253 = true := by decide +kernel
theorem row_254 : rowOK 254 = true := by decide +kernel
theorem row_255 : rowOK 255 = true := by decide +kernel

theorem batch_15 : ([240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_240, row_241, row_242, row_243, row_244, row_245, row_246, row_247, row_248, row_249, row_250, row_251, row_252, row_253, row_254, row_255]

end Holdout696.RightWindow143
