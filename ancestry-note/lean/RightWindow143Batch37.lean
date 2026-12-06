import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_592 : rowOK 592 = true := by decide +kernel
theorem row_593 : rowOK 593 = true := by decide +kernel
theorem row_594 : rowOK 594 = true := by decide +kernel
theorem row_595 : rowOK 595 = true := by decide +kernel
theorem row_596 : rowOK 596 = true := by decide +kernel
theorem row_597 : rowOK 597 = true := by decide +kernel
theorem row_598 : rowOK 598 = true := by decide +kernel
theorem row_599 : rowOK 599 = true := by decide +kernel
theorem row_600 : rowOK 600 = true := by decide +kernel
theorem row_601 : rowOK 601 = true := by decide +kernel
theorem row_602 : rowOK 602 = true := by decide +kernel
theorem row_603 : rowOK 603 = true := by decide +kernel
theorem row_604 : rowOK 604 = true := by decide +kernel
theorem row_605 : rowOK 605 = true := by decide +kernel
theorem row_606 : rowOK 606 = true := by decide +kernel
theorem row_607 : rowOK 607 = true := by decide +kernel

theorem batch_37 : ([592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_592, row_593, row_594, row_595, row_596, row_597, row_598, row_599, row_600, row_601, row_602, row_603, row_604, row_605, row_606, row_607]

end Holdout696.RightWindow143
