import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1136 : rowOK 1136 = true := by decide +kernel
theorem row_1137 : rowOK 1137 = true := by decide +kernel
theorem row_1138 : rowOK 1138 = true := by decide +kernel

theorem batch_71 : ([1136, 1137, 1138].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1136, row_1137, row_1138]

end Holdout696.RightWindow143
