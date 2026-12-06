import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_64 : rowOK 64 = true := by decide +kernel
private theorem row_65 : rowOK 65 = true := by decide +kernel
private theorem row_66 : rowOK 66 = true := by decide +kernel
private theorem row_67 : rowOK 67 = true := by decide +kernel
private theorem row_68 : rowOK 68 = true := by decide +kernel
private theorem row_69 : rowOK 69 = true := by decide +kernel
private theorem row_70 : rowOK 70 = true := by decide +kernel
private theorem row_71 : rowOK 71 = true := by decide +kernel

theorem batch_8 : ([64, 65, 66, 67, 68, 69, 70, 71].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_64, row_65, row_66, row_67, row_68, row_69, row_70, row_71]

end Holdout696.RightWindow125
