import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_0 : rowOK 0 = true := by decide +kernel
private theorem row_1 : rowOK 1 = true := by decide +kernel
private theorem row_2 : rowOK 2 = true := by decide +kernel
private theorem row_3 : rowOK 3 = true := by decide +kernel
private theorem row_4 : rowOK 4 = true := by decide +kernel
private theorem row_5 : rowOK 5 = true := by decide +kernel
private theorem row_6 : rowOK 6 = true := by decide +kernel
private theorem row_7 : rowOK 7 = true := by decide +kernel

theorem batch_0 : ([0, 1, 2, 3, 4, 5, 6, 7].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7]

end Holdout696.RightWindow125
