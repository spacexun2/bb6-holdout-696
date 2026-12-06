import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_896 : rowOK 896 = true := by decide +kernel
theorem row_897 : rowOK 897 = true := by decide +kernel
theorem row_898 : rowOK 898 = true := by decide +kernel
theorem row_899 : rowOK 899 = true := by decide +kernel
theorem row_900 : rowOK 900 = true := by decide +kernel
theorem row_901 : rowOK 901 = true := by decide +kernel
theorem row_902 : rowOK 902 = true := by decide +kernel
theorem row_903 : rowOK 903 = true := by decide +kernel
theorem row_904 : rowOK 904 = true := by decide +kernel
theorem row_905 : rowOK 905 = true := by decide +kernel
theorem row_906 : rowOK 906 = true := by decide +kernel
theorem row_907 : rowOK 907 = true := by decide +kernel
theorem row_908 : rowOK 908 = true := by decide +kernel
theorem row_909 : rowOK 909 = true := by decide +kernel
theorem row_910 : rowOK 910 = true := by decide +kernel
theorem row_911 : rowOK 911 = true := by decide +kernel

theorem batch_56 : ([896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_896, row_897, row_898, row_899, row_900, row_901, row_902, row_903, row_904, row_905, row_906, row_907, row_908, row_909, row_910, row_911]

end Holdout696.RightWindow143
