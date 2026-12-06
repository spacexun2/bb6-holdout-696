import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_336 : rowOK 336 = true := by decide +kernel
theorem row_337 : rowOK 337 = true := by decide +kernel
theorem row_338 : rowOK 338 = true := by decide +kernel
theorem row_339 : rowOK 339 = true := by decide +kernel
theorem row_340 : rowOK 340 = true := by decide +kernel
theorem row_341 : rowOK 341 = true := by decide +kernel
theorem row_342 : rowOK 342 = true := by decide +kernel
theorem row_343 : rowOK 343 = true := by decide +kernel
theorem row_344 : rowOK 344 = true := by decide +kernel
theorem row_345 : rowOK 345 = true := by decide +kernel
theorem row_346 : rowOK 346 = true := by decide +kernel
theorem row_347 : rowOK 347 = true := by decide +kernel
theorem row_348 : rowOK 348 = true := by decide +kernel
theorem row_349 : rowOK 349 = true := by decide +kernel
theorem row_350 : rowOK 350 = true := by decide +kernel
theorem row_351 : rowOK 351 = true := by decide +kernel

theorem batch_21 : ([336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_336, row_337, row_338, row_339, row_340, row_341, row_342, row_343, row_344, row_345, row_346, row_347, row_348, row_349, row_350, row_351]

end Holdout696.RightWindow143
