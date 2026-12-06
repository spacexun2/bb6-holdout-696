import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_64 : rowOK 64 = true := by decide +kernel
theorem row_65 : rowOK 65 = true := by decide +kernel
theorem row_66 : rowOK 66 = true := by decide +kernel
theorem row_67 : rowOK 67 = true := by decide +kernel
theorem row_68 : rowOK 68 = true := by decide +kernel
theorem row_69 : rowOK 69 = true := by decide +kernel
theorem row_70 : rowOK 70 = true := by decide +kernel
theorem row_71 : rowOK 71 = true := by decide +kernel
theorem row_72 : rowOK 72 = true := by decide +kernel
theorem row_73 : rowOK 73 = true := by decide +kernel
theorem row_74 : rowOK 74 = true := by decide +kernel
theorem row_75 : rowOK 75 = true := by decide +kernel
theorem row_76 : rowOK 76 = true := by decide +kernel
theorem row_77 : rowOK 77 = true := by decide +kernel
theorem row_78 : rowOK 78 = true := by decide +kernel
theorem row_79 : rowOK 79 = true := by decide +kernel

theorem batch_4 : ([64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_64, row_65, row_66, row_67, row_68, row_69, row_70, row_71, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79]

end Holdout696.RightWindow143
