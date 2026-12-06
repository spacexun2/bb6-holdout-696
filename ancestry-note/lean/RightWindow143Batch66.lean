import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1056 : rowOK 1056 = true := by decide +kernel
theorem row_1057 : rowOK 1057 = true := by decide +kernel
theorem row_1058 : rowOK 1058 = true := by decide +kernel
theorem row_1059 : rowOK 1059 = true := by decide +kernel
theorem row_1060 : rowOK 1060 = true := by decide +kernel
theorem row_1061 : rowOK 1061 = true := by decide +kernel
theorem row_1062 : rowOK 1062 = true := by decide +kernel
theorem row_1063 : rowOK 1063 = true := by decide +kernel
theorem row_1064 : rowOK 1064 = true := by decide +kernel
theorem row_1065 : rowOK 1065 = true := by decide +kernel
theorem row_1066 : rowOK 1066 = true := by decide +kernel
theorem row_1067 : rowOK 1067 = true := by decide +kernel
theorem row_1068 : rowOK 1068 = true := by decide +kernel
theorem row_1069 : rowOK 1069 = true := by decide +kernel
theorem row_1070 : rowOK 1070 = true := by decide +kernel
theorem row_1071 : rowOK 1071 = true := by decide +kernel

theorem batch_66 : ([1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1056, row_1057, row_1058, row_1059, row_1060, row_1061, row_1062, row_1063, row_1064, row_1065, row_1066, row_1067, row_1068, row_1069, row_1070, row_1071]

end Holdout696.RightWindow143
