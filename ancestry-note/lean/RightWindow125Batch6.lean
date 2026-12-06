import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_48 : rowOK 48 = true := by decide +kernel
private theorem row_49 : rowOK 49 = true := by decide +kernel
private theorem row_50 : rowOK 50 = true := by decide +kernel
private theorem row_51 : rowOK 51 = true := by decide +kernel
private theorem row_52 : rowOK 52 = true := by decide +kernel
private theorem row_53 : rowOK 53 = true := by decide +kernel
private theorem row_54 : rowOK 54 = true := by decide +kernel
private theorem row_55 : rowOK 55 = true := by decide +kernel

theorem batch_6 : ([48, 49, 50, 51, 52, 53, 54, 55].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55]

end Holdout696.RightWindow125
