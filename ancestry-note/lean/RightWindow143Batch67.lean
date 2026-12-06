import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1072 : rowOK 1072 = true := by decide +kernel
theorem row_1073 : rowOK 1073 = true := by decide +kernel
theorem row_1074 : rowOK 1074 = true := by decide +kernel
theorem row_1075 : rowOK 1075 = true := by decide +kernel
theorem row_1076 : rowOK 1076 = true := by decide +kernel
theorem row_1077 : rowOK 1077 = true := by decide +kernel
theorem row_1078 : rowOK 1078 = true := by decide +kernel
theorem row_1079 : rowOK 1079 = true := by decide +kernel
theorem row_1080 : rowOK 1080 = true := by decide +kernel
theorem row_1081 : rowOK 1081 = true := by decide +kernel
theorem row_1082 : rowOK 1082 = true := by decide +kernel
theorem row_1083 : rowOK 1083 = true := by decide +kernel
theorem row_1084 : rowOK 1084 = true := by decide +kernel
theorem row_1085 : rowOK 1085 = true := by decide +kernel
theorem row_1086 : rowOK 1086 = true := by decide +kernel
theorem row_1087 : rowOK 1087 = true := by decide +kernel

theorem batch_67 : ([1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1072, row_1073, row_1074, row_1075, row_1076, row_1077, row_1078, row_1079, row_1080, row_1081, row_1082, row_1083, row_1084, row_1085, row_1086, row_1087]

end Holdout696.RightWindow143
