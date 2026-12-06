import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_528 : rowOK 528 = true := by decide +kernel
theorem row_529 : rowOK 529 = true := by decide +kernel
theorem row_530 : rowOK 530 = true := by decide +kernel
theorem row_531 : rowOK 531 = true := by decide +kernel
theorem row_532 : rowOK 532 = true := by decide +kernel
theorem row_533 : rowOK 533 = true := by decide +kernel
theorem row_534 : rowOK 534 = true := by decide +kernel
theorem row_535 : rowOK 535 = true := by decide +kernel
theorem row_536 : rowOK 536 = true := by decide +kernel
theorem row_537 : rowOK 537 = true := by decide +kernel
theorem row_538 : rowOK 538 = true := by decide +kernel
theorem row_539 : rowOK 539 = true := by decide +kernel
theorem row_540 : rowOK 540 = true := by decide +kernel
theorem row_541 : rowOK 541 = true := by decide +kernel
theorem row_542 : rowOK 542 = true := by decide +kernel
theorem row_543 : rowOK 543 = true := by decide +kernel

theorem batch_33 : ([528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_528, row_529, row_530, row_531, row_532, row_533, row_534, row_535, row_536, row_537, row_538, row_539, row_540, row_541, row_542, row_543]

end Holdout696.RightWindow143
