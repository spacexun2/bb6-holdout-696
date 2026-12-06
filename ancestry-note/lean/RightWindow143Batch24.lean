import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_384 : rowOK 384 = true := by decide +kernel
theorem row_385 : rowOK 385 = true := by decide +kernel
theorem row_386 : rowOK 386 = true := by decide +kernel
theorem row_387 : rowOK 387 = true := by decide +kernel
theorem row_388 : rowOK 388 = true := by decide +kernel
theorem row_389 : rowOK 389 = true := by decide +kernel
theorem row_390 : rowOK 390 = true := by decide +kernel
theorem row_391 : rowOK 391 = true := by decide +kernel
theorem row_392 : rowOK 392 = true := by decide +kernel
theorem row_393 : rowOK 393 = true := by decide +kernel
theorem row_394 : rowOK 394 = true := by decide +kernel
theorem row_395 : rowOK 395 = true := by decide +kernel
theorem row_396 : rowOK 396 = true := by decide +kernel
theorem row_397 : rowOK 397 = true := by decide +kernel
theorem row_398 : rowOK 398 = true := by decide +kernel
theorem row_399 : rowOK 399 = true := by decide +kernel

theorem batch_24 : ([384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_384, row_385, row_386, row_387, row_388, row_389, row_390, row_391, row_392, row_393, row_394, row_395, row_396, row_397, row_398, row_399]

end Holdout696.RightWindow143
