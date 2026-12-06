import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_512 : rowOK 512 = true := by decide +kernel
theorem row_513 : rowOK 513 = true := by decide +kernel
theorem row_514 : rowOK 514 = true := by decide +kernel
theorem row_515 : rowOK 515 = true := by decide +kernel
theorem row_516 : rowOK 516 = true := by decide +kernel
theorem row_517 : rowOK 517 = true := by decide +kernel
theorem row_518 : rowOK 518 = true := by decide +kernel
theorem row_519 : rowOK 519 = true := by decide +kernel
theorem row_520 : rowOK 520 = true := by decide +kernel
theorem row_521 : rowOK 521 = true := by decide +kernel
theorem row_522 : rowOK 522 = true := by decide +kernel
theorem row_523 : rowOK 523 = true := by decide +kernel
theorem row_524 : rowOK 524 = true := by decide +kernel
theorem row_525 : rowOK 525 = true := by decide +kernel
theorem row_526 : rowOK 526 = true := by decide +kernel
theorem row_527 : rowOK 527 = true := by decide +kernel

theorem batch_32 : ([512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_512, row_513, row_514, row_515, row_516, row_517, row_518, row_519, row_520, row_521, row_522, row_523, row_524, row_525, row_526, row_527]

end Holdout696.RightWindow143
