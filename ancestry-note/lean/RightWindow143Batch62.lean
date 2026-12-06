import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_992 : rowOK 992 = true := by decide +kernel
theorem row_993 : rowOK 993 = true := by decide +kernel
theorem row_994 : rowOK 994 = true := by decide +kernel
theorem row_995 : rowOK 995 = true := by decide +kernel
theorem row_996 : rowOK 996 = true := by decide +kernel
theorem row_997 : rowOK 997 = true := by decide +kernel
theorem row_998 : rowOK 998 = true := by decide +kernel
theorem row_999 : rowOK 999 = true := by decide +kernel
theorem row_1000 : rowOK 1000 = true := by decide +kernel
theorem row_1001 : rowOK 1001 = true := by decide +kernel
theorem row_1002 : rowOK 1002 = true := by decide +kernel
theorem row_1003 : rowOK 1003 = true := by decide +kernel
theorem row_1004 : rowOK 1004 = true := by decide +kernel
theorem row_1005 : rowOK 1005 = true := by decide +kernel
theorem row_1006 : rowOK 1006 = true := by decide +kernel
theorem row_1007 : rowOK 1007 = true := by decide +kernel

theorem batch_62 : ([992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_992, row_993, row_994, row_995, row_996, row_997, row_998, row_999, row_1000, row_1001, row_1002, row_1003, row_1004, row_1005, row_1006, row_1007]

end Holdout696.RightWindow143
