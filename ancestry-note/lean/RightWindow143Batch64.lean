import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1024 : rowOK 1024 = true := by decide +kernel
theorem row_1025 : rowOK 1025 = true := by decide +kernel
theorem row_1026 : rowOK 1026 = true := by decide +kernel
theorem row_1027 : rowOK 1027 = true := by decide +kernel
theorem row_1028 : rowOK 1028 = true := by decide +kernel
theorem row_1029 : rowOK 1029 = true := by decide +kernel
theorem row_1030 : rowOK 1030 = true := by decide +kernel
theorem row_1031 : rowOK 1031 = true := by decide +kernel
theorem row_1032 : rowOK 1032 = true := by decide +kernel
theorem row_1033 : rowOK 1033 = true := by decide +kernel
theorem row_1034 : rowOK 1034 = true := by decide +kernel
theorem row_1035 : rowOK 1035 = true := by decide +kernel
theorem row_1036 : rowOK 1036 = true := by decide +kernel
theorem row_1037 : rowOK 1037 = true := by decide +kernel
theorem row_1038 : rowOK 1038 = true := by decide +kernel
theorem row_1039 : rowOK 1039 = true := by decide +kernel

theorem batch_64 : ([1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1024, row_1025, row_1026, row_1027, row_1028, row_1029, row_1030, row_1031, row_1032, row_1033, row_1034, row_1035, row_1036, row_1037, row_1038, row_1039]

end Holdout696.RightWindow143
