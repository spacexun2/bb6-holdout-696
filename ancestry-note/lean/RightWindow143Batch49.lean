import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_784 : rowOK 784 = true := by decide +kernel
theorem row_785 : rowOK 785 = true := by decide +kernel
theorem row_786 : rowOK 786 = true := by decide +kernel
theorem row_787 : rowOK 787 = true := by decide +kernel
theorem row_788 : rowOK 788 = true := by decide +kernel
theorem row_789 : rowOK 789 = true := by decide +kernel
theorem row_790 : rowOK 790 = true := by decide +kernel
theorem row_791 : rowOK 791 = true := by decide +kernel
theorem row_792 : rowOK 792 = true := by decide +kernel
theorem row_793 : rowOK 793 = true := by decide +kernel
theorem row_794 : rowOK 794 = true := by decide +kernel
theorem row_795 : rowOK 795 = true := by decide +kernel
theorem row_796 : rowOK 796 = true := by decide +kernel
theorem row_797 : rowOK 797 = true := by decide +kernel
theorem row_798 : rowOK 798 = true := by decide +kernel
theorem row_799 : rowOK 799 = true := by decide +kernel

theorem batch_49 : ([784, 785, 786, 787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_784, row_785, row_786, row_787, row_788, row_789, row_790, row_791, row_792, row_793, row_794, row_795, row_796, row_797, row_798, row_799]

end Holdout696.RightWindow143
