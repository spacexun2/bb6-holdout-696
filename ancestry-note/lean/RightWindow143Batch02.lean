import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_32 : rowOK 32 = true := by decide +kernel
theorem row_33 : rowOK 33 = true := by decide +kernel
theorem row_34 : rowOK 34 = true := by decide +kernel
theorem row_35 : rowOK 35 = true := by decide +kernel
theorem row_36 : rowOK 36 = true := by decide +kernel
theorem row_37 : rowOK 37 = true := by decide +kernel
theorem row_38 : rowOK 38 = true := by decide +kernel
theorem row_39 : rowOK 39 = true := by decide +kernel
theorem row_40 : rowOK 40 = true := by decide +kernel
theorem row_41 : rowOK 41 = true := by decide +kernel
theorem row_42 : rowOK 42 = true := by decide +kernel
theorem row_43 : rowOK 43 = true := by decide +kernel
theorem row_44 : rowOK 44 = true := by decide +kernel
theorem row_45 : rowOK 45 = true := by decide +kernel
theorem row_46 : rowOK 46 = true := by decide +kernel
theorem row_47 : rowOK 47 = true := by decide +kernel

theorem batch_2 : ([32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39, row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47]

end Holdout696.RightWindow143
