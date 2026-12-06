import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_80 : rowOK 80 = true := by decide +kernel
theorem row_81 : rowOK 81 = true := by decide +kernel
theorem row_82 : rowOK 82 = true := by decide +kernel
theorem row_83 : rowOK 83 = true := by decide +kernel
theorem row_84 : rowOK 84 = true := by decide +kernel
theorem row_85 : rowOK 85 = true := by decide +kernel
theorem row_86 : rowOK 86 = true := by decide +kernel
theorem row_87 : rowOK 87 = true := by decide +kernel
theorem row_88 : rowOK 88 = true := by decide +kernel
theorem row_89 : rowOK 89 = true := by decide +kernel
theorem row_90 : rowOK 90 = true := by decide +kernel
theorem row_91 : rowOK 91 = true := by decide +kernel
theorem row_92 : rowOK 92 = true := by decide +kernel
theorem row_93 : rowOK 93 = true := by decide +kernel
theorem row_94 : rowOK 94 = true := by decide +kernel
theorem row_95 : rowOK 95 = true := by decide +kernel

theorem batch_5 : ([80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_80, row_81, row_82, row_83, row_84, row_85, row_86, row_87, row_88, row_89, row_90, row_91, row_92, row_93, row_94, row_95]

end Holdout696.RightWindow143
