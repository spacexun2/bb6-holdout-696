import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_320 : rowOK 320 = true := by decide +kernel
theorem row_321 : rowOK 321 = true := by decide +kernel
theorem row_322 : rowOK 322 = true := by decide +kernel
theorem row_323 : rowOK 323 = true := by decide +kernel
theorem row_324 : rowOK 324 = true := by decide +kernel
theorem row_325 : rowOK 325 = true := by decide +kernel
theorem row_326 : rowOK 326 = true := by decide +kernel
theorem row_327 : rowOK 327 = true := by decide +kernel
theorem row_328 : rowOK 328 = true := by decide +kernel
theorem row_329 : rowOK 329 = true := by decide +kernel
theorem row_330 : rowOK 330 = true := by decide +kernel
theorem row_331 : rowOK 331 = true := by decide +kernel
theorem row_332 : rowOK 332 = true := by decide +kernel
theorem row_333 : rowOK 333 = true := by decide +kernel
theorem row_334 : rowOK 334 = true := by decide +kernel
theorem row_335 : rowOK 335 = true := by decide +kernel

theorem batch_20 : ([320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_320, row_321, row_322, row_323, row_324, row_325, row_326, row_327, row_328, row_329, row_330, row_331, row_332, row_333, row_334, row_335]

end Holdout696.RightWindow143
