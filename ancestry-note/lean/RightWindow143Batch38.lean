import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_608 : rowOK 608 = true := by decide +kernel
theorem row_609 : rowOK 609 = true := by decide +kernel
theorem row_610 : rowOK 610 = true := by decide +kernel
theorem row_611 : rowOK 611 = true := by decide +kernel
theorem row_612 : rowOK 612 = true := by decide +kernel
theorem row_613 : rowOK 613 = true := by decide +kernel
theorem row_614 : rowOK 614 = true := by decide +kernel
theorem row_615 : rowOK 615 = true := by decide +kernel
theorem row_616 : rowOK 616 = true := by decide +kernel
theorem row_617 : rowOK 617 = true := by decide +kernel
theorem row_618 : rowOK 618 = true := by decide +kernel
theorem row_619 : rowOK 619 = true := by decide +kernel
theorem row_620 : rowOK 620 = true := by decide +kernel
theorem row_621 : rowOK 621 = true := by decide +kernel
theorem row_622 : rowOK 622 = true := by decide +kernel
theorem row_623 : rowOK 623 = true := by decide +kernel

theorem batch_38 : ([608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_608, row_609, row_610, row_611, row_612, row_613, row_614, row_615, row_616, row_617, row_618, row_619, row_620, row_621, row_622, row_623]

end Holdout696.RightWindow143
