import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_8 : rowOK 8 = true := by decide +kernel
private theorem row_9 : rowOK 9 = true := by decide +kernel
private theorem row_10 : rowOK 10 = true := by decide +kernel
private theorem row_11 : rowOK 11 = true := by decide +kernel
private theorem row_12 : rowOK 12 = true := by decide +kernel
private theorem row_13 : rowOK 13 = true := by decide +kernel
private theorem row_14 : rowOK 14 = true := by decide +kernel
private theorem row_15 : rowOK 15 = true := by decide +kernel

theorem batch_1 : ([8, 9, 10, 11, 12, 13, 14, 15].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15]

end Holdout696.RightWindow125
