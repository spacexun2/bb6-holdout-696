import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_672 : rowOK 672 = true := by decide +kernel
theorem row_673 : rowOK 673 = true := by decide +kernel
theorem row_674 : rowOK 674 = true := by decide +kernel
theorem row_675 : rowOK 675 = true := by decide +kernel
theorem row_676 : rowOK 676 = true := by decide +kernel
theorem row_677 : rowOK 677 = true := by decide +kernel
theorem row_678 : rowOK 678 = true := by decide +kernel
theorem row_679 : rowOK 679 = true := by decide +kernel
theorem row_680 : rowOK 680 = true := by decide +kernel
theorem row_681 : rowOK 681 = true := by decide +kernel
theorem row_682 : rowOK 682 = true := by decide +kernel
theorem row_683 : rowOK 683 = true := by decide +kernel
theorem row_684 : rowOK 684 = true := by decide +kernel
theorem row_685 : rowOK 685 = true := by decide +kernel
theorem row_686 : rowOK 686 = true := by decide +kernel
theorem row_687 : rowOK 687 = true := by decide +kernel

theorem batch_42 : ([672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_672, row_673, row_674, row_675, row_676, row_677, row_678, row_679, row_680, row_681, row_682, row_683, row_684, row_685, row_686, row_687]

end Holdout696.RightWindow143
