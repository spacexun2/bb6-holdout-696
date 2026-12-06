import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_40 : rowOK 40 = true := by decide +kernel
private theorem row_41 : rowOK 41 = true := by decide +kernel
private theorem row_42 : rowOK 42 = true := by decide +kernel
private theorem row_43 : rowOK 43 = true := by decide +kernel
private theorem row_44 : rowOK 44 = true := by decide +kernel
private theorem row_45 : rowOK 45 = true := by decide +kernel
private theorem row_46 : rowOK 46 = true := by decide +kernel
private theorem row_47 : rowOK 47 = true := by decide +kernel

theorem batch_5 : ([40, 41, 42, 43, 44, 45, 46, 47].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47]

end Holdout696.RightWindow125
