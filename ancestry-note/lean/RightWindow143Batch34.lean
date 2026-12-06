import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_544 : rowOK 544 = true := by decide +kernel
theorem row_545 : rowOK 545 = true := by decide +kernel
theorem row_546 : rowOK 546 = true := by decide +kernel
theorem row_547 : rowOK 547 = true := by decide +kernel
theorem row_548 : rowOK 548 = true := by decide +kernel
theorem row_549 : rowOK 549 = true := by decide +kernel
theorem row_550 : rowOK 550 = true := by decide +kernel
theorem row_551 : rowOK 551 = true := by decide +kernel
theorem row_552 : rowOK 552 = true := by decide +kernel
theorem row_553 : rowOK 553 = true := by decide +kernel
theorem row_554 : rowOK 554 = true := by decide +kernel
theorem row_555 : rowOK 555 = true := by decide +kernel
theorem row_556 : rowOK 556 = true := by decide +kernel
theorem row_557 : rowOK 557 = true := by decide +kernel
theorem row_558 : rowOK 558 = true := by decide +kernel
theorem row_559 : rowOK 559 = true := by decide +kernel

theorem batch_34 : ([544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_544, row_545, row_546, row_547, row_548, row_549, row_550, row_551, row_552, row_553, row_554, row_555, row_556, row_557, row_558, row_559]

end Holdout696.RightWindow143
