import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_624 : rowOK 624 = true := by decide +kernel
theorem row_625 : rowOK 625 = true := by decide +kernel
theorem row_626 : rowOK 626 = true := by decide +kernel
theorem row_627 : rowOK 627 = true := by decide +kernel
theorem row_628 : rowOK 628 = true := by decide +kernel
theorem row_629 : rowOK 629 = true := by decide +kernel
theorem row_630 : rowOK 630 = true := by decide +kernel
theorem row_631 : rowOK 631 = true := by decide +kernel
theorem row_632 : rowOK 632 = true := by decide +kernel
theorem row_633 : rowOK 633 = true := by decide +kernel
theorem row_634 : rowOK 634 = true := by decide +kernel
theorem row_635 : rowOK 635 = true := by decide +kernel
theorem row_636 : rowOK 636 = true := by decide +kernel
theorem row_637 : rowOK 637 = true := by decide +kernel
theorem row_638 : rowOK 638 = true := by decide +kernel
theorem row_639 : rowOK 639 = true := by decide +kernel

theorem batch_39 : ([624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_624, row_625, row_626, row_627, row_628, row_629, row_630, row_631, row_632, row_633, row_634, row_635, row_636, row_637, row_638, row_639]

end Holdout696.RightWindow143
