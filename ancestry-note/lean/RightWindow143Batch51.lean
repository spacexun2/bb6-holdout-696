import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_816 : rowOK 816 = true := by decide +kernel
theorem row_817 : rowOK 817 = true := by decide +kernel
theorem row_818 : rowOK 818 = true := by decide +kernel
theorem row_819 : rowOK 819 = true := by decide +kernel
theorem row_820 : rowOK 820 = true := by decide +kernel
theorem row_821 : rowOK 821 = true := by decide +kernel
theorem row_822 : rowOK 822 = true := by decide +kernel
theorem row_823 : rowOK 823 = true := by decide +kernel
theorem row_824 : rowOK 824 = true := by decide +kernel
theorem row_825 : rowOK 825 = true := by decide +kernel
theorem row_826 : rowOK 826 = true := by decide +kernel
theorem row_827 : rowOK 827 = true := by decide +kernel
theorem row_828 : rowOK 828 = true := by decide +kernel
theorem row_829 : rowOK 829 = true := by decide +kernel
theorem row_830 : rowOK 830 = true := by decide +kernel
theorem row_831 : rowOK 831 = true := by decide +kernel

theorem batch_51 : ([816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_816, row_817, row_818, row_819, row_820, row_821, row_822, row_823, row_824, row_825, row_826, row_827, row_828, row_829, row_830, row_831]

end Holdout696.RightWindow143
