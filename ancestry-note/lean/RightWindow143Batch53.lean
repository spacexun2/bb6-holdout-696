import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_848 : rowOK 848 = true := by decide +kernel
theorem row_849 : rowOK 849 = true := by decide +kernel
theorem row_850 : rowOK 850 = true := by decide +kernel
theorem row_851 : rowOK 851 = true := by decide +kernel
theorem row_852 : rowOK 852 = true := by decide +kernel
theorem row_853 : rowOK 853 = true := by decide +kernel
theorem row_854 : rowOK 854 = true := by decide +kernel
theorem row_855 : rowOK 855 = true := by decide +kernel
theorem row_856 : rowOK 856 = true := by decide +kernel
theorem row_857 : rowOK 857 = true := by decide +kernel
theorem row_858 : rowOK 858 = true := by decide +kernel
theorem row_859 : rowOK 859 = true := by decide +kernel
theorem row_860 : rowOK 860 = true := by decide +kernel
theorem row_861 : rowOK 861 = true := by decide +kernel
theorem row_862 : rowOK 862 = true := by decide +kernel
theorem row_863 : rowOK 863 = true := by decide +kernel

theorem batch_53 : ([848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 858, 859, 860, 861, 862, 863].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_848, row_849, row_850, row_851, row_852, row_853, row_854, row_855, row_856, row_857, row_858, row_859, row_860, row_861, row_862, row_863]

end Holdout696.RightWindow143
