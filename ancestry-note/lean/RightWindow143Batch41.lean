import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_656 : rowOK 656 = true := by decide +kernel
theorem row_657 : rowOK 657 = true := by decide +kernel
theorem row_658 : rowOK 658 = true := by decide +kernel
theorem row_659 : rowOK 659 = true := by decide +kernel
theorem row_660 : rowOK 660 = true := by decide +kernel
theorem row_661 : rowOK 661 = true := by decide +kernel
theorem row_662 : rowOK 662 = true := by decide +kernel
theorem row_663 : rowOK 663 = true := by decide +kernel
theorem row_664 : rowOK 664 = true := by decide +kernel
theorem row_665 : rowOK 665 = true := by decide +kernel
theorem row_666 : rowOK 666 = true := by decide +kernel
theorem row_667 : rowOK 667 = true := by decide +kernel
theorem row_668 : rowOK 668 = true := by decide +kernel
theorem row_669 : rowOK 669 = true := by decide +kernel
theorem row_670 : rowOK 670 = true := by decide +kernel
theorem row_671 : rowOK 671 = true := by decide +kernel

theorem batch_41 : ([656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_656, row_657, row_658, row_659, row_660, row_661, row_662, row_663, row_664, row_665, row_666, row_667, row_668, row_669, row_670, row_671]

end Holdout696.RightWindow143
