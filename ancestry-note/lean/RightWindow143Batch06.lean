import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_96 : rowOK 96 = true := by decide +kernel
theorem row_97 : rowOK 97 = true := by decide +kernel
theorem row_98 : rowOK 98 = true := by decide +kernel
theorem row_99 : rowOK 99 = true := by decide +kernel
theorem row_100 : rowOK 100 = true := by decide +kernel
theorem row_101 : rowOK 101 = true := by decide +kernel
theorem row_102 : rowOK 102 = true := by decide +kernel
theorem row_103 : rowOK 103 = true := by decide +kernel
theorem row_104 : rowOK 104 = true := by decide +kernel
theorem row_105 : rowOK 105 = true := by decide +kernel
theorem row_106 : rowOK 106 = true := by decide +kernel
theorem row_107 : rowOK 107 = true := by decide +kernel
theorem row_108 : rowOK 108 = true := by decide +kernel
theorem row_109 : rowOK 109 = true := by decide +kernel
theorem row_110 : rowOK 110 = true := by decide +kernel
theorem row_111 : rowOK 111 = true := by decide +kernel

theorem batch_6 : ([96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_96, row_97, row_98, row_99, row_100, row_101, row_102, row_103, row_104, row_105, row_106, row_107, row_108, row_109, row_110, row_111]

end Holdout696.RightWindow143
