import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_32 : rowOK 32 = true := by decide +kernel
private theorem row_33 : rowOK 33 = true := by decide +kernel
private theorem row_34 : rowOK 34 = true := by decide +kernel
private theorem row_35 : rowOK 35 = true := by decide +kernel
private theorem row_36 : rowOK 36 = true := by decide +kernel
private theorem row_37 : rowOK 37 = true := by decide +kernel
private theorem row_38 : rowOK 38 = true := by decide +kernel
private theorem row_39 : rowOK 39 = true := by decide +kernel

theorem batch_4 : ([32, 33, 34, 35, 36, 37, 38, 39].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39]

end Holdout696.RightWindow125
