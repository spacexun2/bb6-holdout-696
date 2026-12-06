import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_640 : rowOK 640 = true := by decide +kernel
theorem row_641 : rowOK 641 = true := by decide +kernel
theorem row_642 : rowOK 642 = true := by decide +kernel
theorem row_643 : rowOK 643 = true := by decide +kernel
theorem row_644 : rowOK 644 = true := by decide +kernel
theorem row_645 : rowOK 645 = true := by decide +kernel
theorem row_646 : rowOK 646 = true := by decide +kernel
theorem row_647 : rowOK 647 = true := by decide +kernel
theorem row_648 : rowOK 648 = true := by decide +kernel
theorem row_649 : rowOK 649 = true := by decide +kernel
theorem row_650 : rowOK 650 = true := by decide +kernel
theorem row_651 : rowOK 651 = true := by decide +kernel
theorem row_652 : rowOK 652 = true := by decide +kernel
theorem row_653 : rowOK 653 = true := by decide +kernel
theorem row_654 : rowOK 654 = true := by decide +kernel
theorem row_655 : rowOK 655 = true := by decide +kernel

theorem batch_40 : ([640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_640, row_641, row_642, row_643, row_644, row_645, row_646, row_647, row_648, row_649, row_650, row_651, row_652, row_653, row_654, row_655]

end Holdout696.RightWindow143
