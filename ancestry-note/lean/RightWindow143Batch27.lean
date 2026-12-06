import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_432 : rowOK 432 = true := by decide +kernel
theorem row_433 : rowOK 433 = true := by decide +kernel
theorem row_434 : rowOK 434 = true := by decide +kernel
theorem row_435 : rowOK 435 = true := by decide +kernel
theorem row_436 : rowOK 436 = true := by decide +kernel
theorem row_437 : rowOK 437 = true := by decide +kernel
theorem row_438 : rowOK 438 = true := by decide +kernel
theorem row_439 : rowOK 439 = true := by decide +kernel
theorem row_440 : rowOK 440 = true := by decide +kernel
theorem row_441 : rowOK 441 = true := by decide +kernel
theorem row_442 : rowOK 442 = true := by decide +kernel
theorem row_443 : rowOK 443 = true := by decide +kernel
theorem row_444 : rowOK 444 = true := by decide +kernel
theorem row_445 : rowOK 445 = true := by decide +kernel
theorem row_446 : rowOK 446 = true := by decide +kernel
theorem row_447 : rowOK 447 = true := by decide +kernel

theorem batch_27 : ([432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_432, row_433, row_434, row_435, row_436, row_437, row_438, row_439, row_440, row_441, row_442, row_443, row_444, row_445, row_446, row_447]

end Holdout696.RightWindow143
