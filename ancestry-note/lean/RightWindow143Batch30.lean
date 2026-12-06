import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_480 : rowOK 480 = true := by decide +kernel
theorem row_481 : rowOK 481 = true := by decide +kernel
theorem row_482 : rowOK 482 = true := by decide +kernel
theorem row_483 : rowOK 483 = true := by decide +kernel
theorem row_484 : rowOK 484 = true := by decide +kernel
theorem row_485 : rowOK 485 = true := by decide +kernel
theorem row_486 : rowOK 486 = true := by decide +kernel
theorem row_487 : rowOK 487 = true := by decide +kernel
theorem row_488 : rowOK 488 = true := by decide +kernel
theorem row_489 : rowOK 489 = true := by decide +kernel
theorem row_490 : rowOK 490 = true := by decide +kernel
theorem row_491 : rowOK 491 = true := by decide +kernel
theorem row_492 : rowOK 492 = true := by decide +kernel
theorem row_493 : rowOK 493 = true := by decide +kernel
theorem row_494 : rowOK 494 = true := by decide +kernel
theorem row_495 : rowOK 495 = true := by decide +kernel

theorem batch_30 : ([480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_480, row_481, row_482, row_483, row_484, row_485, row_486, row_487, row_488, row_489, row_490, row_491, row_492, row_493, row_494, row_495]

end Holdout696.RightWindow143
