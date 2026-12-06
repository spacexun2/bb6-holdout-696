import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_576 : rowOK 576 = true := by decide +kernel
theorem row_577 : rowOK 577 = true := by decide +kernel
theorem row_578 : rowOK 578 = true := by decide +kernel
theorem row_579 : rowOK 579 = true := by decide +kernel
theorem row_580 : rowOK 580 = true := by decide +kernel
theorem row_581 : rowOK 581 = true := by decide +kernel
theorem row_582 : rowOK 582 = true := by decide +kernel
theorem row_583 : rowOK 583 = true := by decide +kernel
theorem row_584 : rowOK 584 = true := by decide +kernel
theorem row_585 : rowOK 585 = true := by decide +kernel
theorem row_586 : rowOK 586 = true := by decide +kernel
theorem row_587 : rowOK 587 = true := by decide +kernel
theorem row_588 : rowOK 588 = true := by decide +kernel
theorem row_589 : rowOK 589 = true := by decide +kernel
theorem row_590 : rowOK 590 = true := by decide +kernel
theorem row_591 : rowOK 591 = true := by decide +kernel

theorem batch_36 : ([576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_576, row_577, row_578, row_579, row_580, row_581, row_582, row_583, row_584, row_585, row_586, row_587, row_588, row_589, row_590, row_591]

end Holdout696.RightWindow143
