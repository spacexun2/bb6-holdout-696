import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_560 : rowOK 560 = true := by decide +kernel
theorem row_561 : rowOK 561 = true := by decide +kernel
theorem row_562 : rowOK 562 = true := by decide +kernel
theorem row_563 : rowOK 563 = true := by decide +kernel
theorem row_564 : rowOK 564 = true := by decide +kernel
theorem row_565 : rowOK 565 = true := by decide +kernel
theorem row_566 : rowOK 566 = true := by decide +kernel
theorem row_567 : rowOK 567 = true := by decide +kernel
theorem row_568 : rowOK 568 = true := by decide +kernel
theorem row_569 : rowOK 569 = true := by decide +kernel
theorem row_570 : rowOK 570 = true := by decide +kernel
theorem row_571 : rowOK 571 = true := by decide +kernel
theorem row_572 : rowOK 572 = true := by decide +kernel
theorem row_573 : rowOK 573 = true := by decide +kernel
theorem row_574 : rowOK 574 = true := by decide +kernel
theorem row_575 : rowOK 575 = true := by decide +kernel

theorem batch_35 : ([560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_560, row_561, row_562, row_563, row_564, row_565, row_566, row_567, row_568, row_569, row_570, row_571, row_572, row_573, row_574, row_575]

end Holdout696.RightWindow143
