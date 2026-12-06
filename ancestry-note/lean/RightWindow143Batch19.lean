import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_304 : rowOK 304 = true := by decide +kernel
theorem row_305 : rowOK 305 = true := by decide +kernel
theorem row_306 : rowOK 306 = true := by decide +kernel
theorem row_307 : rowOK 307 = true := by decide +kernel
theorem row_308 : rowOK 308 = true := by decide +kernel
theorem row_309 : rowOK 309 = true := by decide +kernel
theorem row_310 : rowOK 310 = true := by decide +kernel
theorem row_311 : rowOK 311 = true := by decide +kernel
theorem row_312 : rowOK 312 = true := by decide +kernel
theorem row_313 : rowOK 313 = true := by decide +kernel
theorem row_314 : rowOK 314 = true := by decide +kernel
theorem row_315 : rowOK 315 = true := by decide +kernel
theorem row_316 : rowOK 316 = true := by decide +kernel
theorem row_317 : rowOK 317 = true := by decide +kernel
theorem row_318 : rowOK 318 = true := by decide +kernel
theorem row_319 : rowOK 319 = true := by decide +kernel

theorem batch_19 : ([304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_304, row_305, row_306, row_307, row_308, row_309, row_310, row_311, row_312, row_313, row_314, row_315, row_316, row_317, row_318, row_319]

end Holdout696.RightWindow143
