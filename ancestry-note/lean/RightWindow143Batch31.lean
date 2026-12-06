import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_496 : rowOK 496 = true := by decide +kernel
theorem row_497 : rowOK 497 = true := by decide +kernel
theorem row_498 : rowOK 498 = true := by decide +kernel
theorem row_499 : rowOK 499 = true := by decide +kernel
theorem row_500 : rowOK 500 = true := by decide +kernel
theorem row_501 : rowOK 501 = true := by decide +kernel
theorem row_502 : rowOK 502 = true := by decide +kernel
theorem row_503 : rowOK 503 = true := by decide +kernel
theorem row_504 : rowOK 504 = true := by decide +kernel
theorem row_505 : rowOK 505 = true := by decide +kernel
theorem row_506 : rowOK 506 = true := by decide +kernel
theorem row_507 : rowOK 507 = true := by decide +kernel
theorem row_508 : rowOK 508 = true := by decide +kernel
theorem row_509 : rowOK 509 = true := by decide +kernel
theorem row_510 : rowOK 510 = true := by decide +kernel
theorem row_511 : rowOK 511 = true := by decide +kernel

theorem batch_31 : ([496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_496, row_497, row_498, row_499, row_500, row_501, row_502, row_503, row_504, row_505, row_506, row_507, row_508, row_509, row_510, row_511]

end Holdout696.RightWindow143
