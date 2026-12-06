import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_352 : rowOK 352 = true := by decide +kernel
theorem row_353 : rowOK 353 = true := by decide +kernel
theorem row_354 : rowOK 354 = true := by decide +kernel
theorem row_355 : rowOK 355 = true := by decide +kernel
theorem row_356 : rowOK 356 = true := by decide +kernel
theorem row_357 : rowOK 357 = true := by decide +kernel
theorem row_358 : rowOK 358 = true := by decide +kernel
theorem row_359 : rowOK 359 = true := by decide +kernel
theorem row_360 : rowOK 360 = true := by decide +kernel
theorem row_361 : rowOK 361 = true := by decide +kernel
theorem row_362 : rowOK 362 = true := by decide +kernel
theorem row_363 : rowOK 363 = true := by decide +kernel
theorem row_364 : rowOK 364 = true := by decide +kernel
theorem row_365 : rowOK 365 = true := by decide +kernel
theorem row_366 : rowOK 366 = true := by decide +kernel
theorem row_367 : rowOK 367 = true := by decide +kernel

theorem batch_22 : ([352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_352, row_353, row_354, row_355, row_356, row_357, row_358, row_359, row_360, row_361, row_362, row_363, row_364, row_365, row_366, row_367]

end Holdout696.RightWindow143
