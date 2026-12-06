import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_368 : rowOK 368 = true := by decide +kernel
theorem row_369 : rowOK 369 = true := by decide +kernel
theorem row_370 : rowOK 370 = true := by decide +kernel
theorem row_371 : rowOK 371 = true := by decide +kernel
theorem row_372 : rowOK 372 = true := by decide +kernel
theorem row_373 : rowOK 373 = true := by decide +kernel
theorem row_374 : rowOK 374 = true := by decide +kernel
theorem row_375 : rowOK 375 = true := by decide +kernel
theorem row_376 : rowOK 376 = true := by decide +kernel
theorem row_377 : rowOK 377 = true := by decide +kernel
theorem row_378 : rowOK 378 = true := by decide +kernel
theorem row_379 : rowOK 379 = true := by decide +kernel
theorem row_380 : rowOK 380 = true := by decide +kernel
theorem row_381 : rowOK 381 = true := by decide +kernel
theorem row_382 : rowOK 382 = true := by decide +kernel
theorem row_383 : rowOK 383 = true := by decide +kernel

theorem batch_23 : ([368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_368, row_369, row_370, row_371, row_372, row_373, row_374, row_375, row_376, row_377, row_378, row_379, row_380, row_381, row_382, row_383]

end Holdout696.RightWindow143
