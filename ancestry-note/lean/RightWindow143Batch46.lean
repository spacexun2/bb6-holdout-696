import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_736 : rowOK 736 = true := by decide +kernel
theorem row_737 : rowOK 737 = true := by decide +kernel
theorem row_738 : rowOK 738 = true := by decide +kernel
theorem row_739 : rowOK 739 = true := by decide +kernel
theorem row_740 : rowOK 740 = true := by decide +kernel
theorem row_741 : rowOK 741 = true := by decide +kernel
theorem row_742 : rowOK 742 = true := by decide +kernel
theorem row_743 : rowOK 743 = true := by decide +kernel
theorem row_744 : rowOK 744 = true := by decide +kernel
theorem row_745 : rowOK 745 = true := by decide +kernel
theorem row_746 : rowOK 746 = true := by decide +kernel
theorem row_747 : rowOK 747 = true := by decide +kernel
theorem row_748 : rowOK 748 = true := by decide +kernel
theorem row_749 : rowOK 749 = true := by decide +kernel
theorem row_750 : rowOK 750 = true := by decide +kernel
theorem row_751 : rowOK 751 = true := by decide +kernel

theorem batch_46 : ([736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_736, row_737, row_738, row_739, row_740, row_741, row_742, row_743, row_744, row_745, row_746, row_747, row_748, row_749, row_750, row_751]

end Holdout696.RightWindow143
