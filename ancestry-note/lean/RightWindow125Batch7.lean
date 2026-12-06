import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_56 : rowOK 56 = true := by decide +kernel
private theorem row_57 : rowOK 57 = true := by decide +kernel
private theorem row_58 : rowOK 58 = true := by decide +kernel
private theorem row_59 : rowOK 59 = true := by decide +kernel
private theorem row_60 : rowOK 60 = true := by decide +kernel
private theorem row_61 : rowOK 61 = true := by decide +kernel
private theorem row_62 : rowOK 62 = true := by decide +kernel
private theorem row_63 : rowOK 63 = true := by decide +kernel

theorem batch_7 : ([56, 57, 58, 59, 60, 61, 62, 63].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63]

end Holdout696.RightWindow125
