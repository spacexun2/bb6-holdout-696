import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_272 : rowOK 272 = true := by decide +kernel
theorem row_273 : rowOK 273 = true := by decide +kernel
theorem row_274 : rowOK 274 = true := by decide +kernel
theorem row_275 : rowOK 275 = true := by decide +kernel
theorem row_276 : rowOK 276 = true := by decide +kernel
theorem row_277 : rowOK 277 = true := by decide +kernel
theorem row_278 : rowOK 278 = true := by decide +kernel
theorem row_279 : rowOK 279 = true := by decide +kernel
theorem row_280 : rowOK 280 = true := by decide +kernel
theorem row_281 : rowOK 281 = true := by decide +kernel
theorem row_282 : rowOK 282 = true := by decide +kernel
theorem row_283 : rowOK 283 = true := by decide +kernel
theorem row_284 : rowOK 284 = true := by decide +kernel
theorem row_285 : rowOK 285 = true := by decide +kernel
theorem row_286 : rowOK 286 = true := by decide +kernel
theorem row_287 : rowOK 287 = true := by decide +kernel

theorem batch_17 : ([272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_272, row_273, row_274, row_275, row_276, row_277, row_278, row_279, row_280, row_281, row_282, row_283, row_284, row_285, row_286, row_287]

end Holdout696.RightWindow143
