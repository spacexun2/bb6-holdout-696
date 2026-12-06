import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_912 : rowOK 912 = true := by decide +kernel
theorem row_913 : rowOK 913 = true := by decide +kernel
theorem row_914 : rowOK 914 = true := by decide +kernel
theorem row_915 : rowOK 915 = true := by decide +kernel
theorem row_916 : rowOK 916 = true := by decide +kernel
theorem row_917 : rowOK 917 = true := by decide +kernel
theorem row_918 : rowOK 918 = true := by decide +kernel
theorem row_919 : rowOK 919 = true := by decide +kernel
theorem row_920 : rowOK 920 = true := by decide +kernel
theorem row_921 : rowOK 921 = true := by decide +kernel
theorem row_922 : rowOK 922 = true := by decide +kernel
theorem row_923 : rowOK 923 = true := by decide +kernel
theorem row_924 : rowOK 924 = true := by decide +kernel
theorem row_925 : rowOK 925 = true := by decide +kernel
theorem row_926 : rowOK 926 = true := by decide +kernel
theorem row_927 : rowOK 927 = true := by decide +kernel

theorem batch_57 : ([912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_912, row_913, row_914, row_915, row_916, row_917, row_918, row_919, row_920, row_921, row_922, row_923, row_924, row_925, row_926, row_927]

end Holdout696.RightWindow143
