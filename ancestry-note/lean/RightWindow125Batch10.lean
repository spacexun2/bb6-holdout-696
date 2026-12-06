import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_80 : rowOK 80 = true := by decide +kernel
private theorem row_81 : rowOK 81 = true := by decide +kernel
private theorem row_82 : rowOK 82 = true := by decide +kernel
private theorem row_83 : rowOK 83 = true := by decide +kernel
private theorem row_84 : rowOK 84 = true := by decide +kernel
private theorem row_85 : rowOK 85 = true := by decide +kernel

theorem batch_10 : ([80, 81, 82, 83, 84, 85].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_80, row_81, row_82, row_83, row_84, row_85]

end Holdout696.RightWindow125
