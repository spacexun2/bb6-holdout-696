import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_24 : rowOK 24 = true := by decide +kernel
private theorem row_25 : rowOK 25 = true := by decide +kernel
private theorem row_26 : rowOK 26 = true := by decide +kernel
private theorem row_27 : rowOK 27 = true := by decide +kernel
private theorem row_28 : rowOK 28 = true := by decide +kernel
private theorem row_29 : rowOK 29 = true := by decide +kernel
private theorem row_30 : rowOK 30 = true := by decide +kernel
private theorem row_31 : rowOK 31 = true := by decide +kernel

theorem batch_3 : ([24, 25, 26, 27, 28, 29, 30, 31].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31]

end Holdout696.RightWindow125
