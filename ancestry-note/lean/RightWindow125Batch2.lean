import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_16 : rowOK 16 = true := by decide +kernel
private theorem row_17 : rowOK 17 = true := by decide +kernel
private theorem row_18 : rowOK 18 = true := by decide +kernel
private theorem row_19 : rowOK 19 = true := by decide +kernel
private theorem row_20 : rowOK 20 = true := by decide +kernel
private theorem row_21 : rowOK 21 = true := by decide +kernel
private theorem row_22 : rowOK 22 = true := by decide +kernel
private theorem row_23 : rowOK 23 = true := by decide +kernel

theorem batch_2 : ([16, 17, 18, 19, 20, 21, 22, 23].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_16, row_17, row_18, row_19, row_20, row_21, row_22, row_23]

end Holdout696.RightWindow125
