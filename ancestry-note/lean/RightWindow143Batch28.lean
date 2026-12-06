import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_448 : rowOK 448 = true := by decide +kernel
theorem row_449 : rowOK 449 = true := by decide +kernel
theorem row_450 : rowOK 450 = true := by decide +kernel
theorem row_451 : rowOK 451 = true := by decide +kernel
theorem row_452 : rowOK 452 = true := by decide +kernel
theorem row_453 : rowOK 453 = true := by decide +kernel
theorem row_454 : rowOK 454 = true := by decide +kernel
theorem row_455 : rowOK 455 = true := by decide +kernel
theorem row_456 : rowOK 456 = true := by decide +kernel
theorem row_457 : rowOK 457 = true := by decide +kernel
theorem row_458 : rowOK 458 = true := by decide +kernel
theorem row_459 : rowOK 459 = true := by decide +kernel
theorem row_460 : rowOK 460 = true := by decide +kernel
theorem row_461 : rowOK 461 = true := by decide +kernel
theorem row_462 : rowOK 462 = true := by decide +kernel
theorem row_463 : rowOK 463 = true := by decide +kernel

theorem batch_28 : ([448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_448, row_449, row_450, row_451, row_452, row_453, row_454, row_455, row_456, row_457, row_458, row_459, row_460, row_461, row_462, row_463]

end Holdout696.RightWindow143
