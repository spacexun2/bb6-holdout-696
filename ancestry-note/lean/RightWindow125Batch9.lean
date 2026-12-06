import RightWindow125Data

namespace Holdout696.RightWindow125

set_option maxRecDepth 30000

private theorem row_72 : rowOK 72 = true := by decide +kernel
private theorem row_73 : rowOK 73 = true := by decide +kernel
private theorem row_74 : rowOK 74 = true := by decide +kernel
private theorem row_75 : rowOK 75 = true := by decide +kernel
private theorem row_76 : rowOK 76 = true := by decide +kernel
private theorem row_77 : rowOK 77 = true := by decide +kernel
private theorem row_78 : rowOK 78 = true := by decide +kernel
private theorem row_79 : rowOK 79 = true := by decide +kernel

theorem batch_9 : ([72, 73, 74, 75, 76, 77, 78, 79].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79]

end Holdout696.RightWindow125
