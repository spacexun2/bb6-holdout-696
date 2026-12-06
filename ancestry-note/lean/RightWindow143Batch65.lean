import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1040 : rowOK 1040 = true := by decide +kernel
theorem row_1041 : rowOK 1041 = true := by decide +kernel
theorem row_1042 : rowOK 1042 = true := by decide +kernel
theorem row_1043 : rowOK 1043 = true := by decide +kernel
theorem row_1044 : rowOK 1044 = true := by decide +kernel
theorem row_1045 : rowOK 1045 = true := by decide +kernel
theorem row_1046 : rowOK 1046 = true := by decide +kernel
theorem row_1047 : rowOK 1047 = true := by decide +kernel
theorem row_1048 : rowOK 1048 = true := by decide +kernel
theorem row_1049 : rowOK 1049 = true := by decide +kernel
theorem row_1050 : rowOK 1050 = true := by decide +kernel
theorem row_1051 : rowOK 1051 = true := by decide +kernel
theorem row_1052 : rowOK 1052 = true := by decide +kernel
theorem row_1053 : rowOK 1053 = true := by decide +kernel
theorem row_1054 : rowOK 1054 = true := by decide +kernel
theorem row_1055 : rowOK 1055 = true := by decide +kernel

theorem batch_65 : ([1040, 1041, 1042, 1043, 1044, 1045, 1046, 1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1040, row_1041, row_1042, row_1043, row_1044, row_1045, row_1046, row_1047, row_1048, row_1049, row_1050, row_1051, row_1052, row_1053, row_1054, row_1055]

end Holdout696.RightWindow143
