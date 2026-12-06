import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_464 : rowOK 464 = true := by decide +kernel
theorem row_465 : rowOK 465 = true := by decide +kernel
theorem row_466 : rowOK 466 = true := by decide +kernel
theorem row_467 : rowOK 467 = true := by decide +kernel
theorem row_468 : rowOK 468 = true := by decide +kernel
theorem row_469 : rowOK 469 = true := by decide +kernel
theorem row_470 : rowOK 470 = true := by decide +kernel
theorem row_471 : rowOK 471 = true := by decide +kernel
theorem row_472 : rowOK 472 = true := by decide +kernel
theorem row_473 : rowOK 473 = true := by decide +kernel
theorem row_474 : rowOK 474 = true := by decide +kernel
theorem row_475 : rowOK 475 = true := by decide +kernel
theorem row_476 : rowOK 476 = true := by decide +kernel
theorem row_477 : rowOK 477 = true := by decide +kernel
theorem row_478 : rowOK 478 = true := by decide +kernel
theorem row_479 : rowOK 479 = true := by decide +kernel

theorem batch_29 : ([464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_464, row_465, row_466, row_467, row_468, row_469, row_470, row_471, row_472, row_473, row_474, row_475, row_476, row_477, row_478, row_479]

end Holdout696.RightWindow143
