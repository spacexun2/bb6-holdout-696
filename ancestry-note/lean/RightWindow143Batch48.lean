import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_768 : rowOK 768 = true := by decide +kernel
theorem row_769 : rowOK 769 = true := by decide +kernel
theorem row_770 : rowOK 770 = true := by decide +kernel
theorem row_771 : rowOK 771 = true := by decide +kernel
theorem row_772 : rowOK 772 = true := by decide +kernel
theorem row_773 : rowOK 773 = true := by decide +kernel
theorem row_774 : rowOK 774 = true := by decide +kernel
theorem row_775 : rowOK 775 = true := by decide +kernel
theorem row_776 : rowOK 776 = true := by decide +kernel
theorem row_777 : rowOK 777 = true := by decide +kernel
theorem row_778 : rowOK 778 = true := by decide +kernel
theorem row_779 : rowOK 779 = true := by decide +kernel
theorem row_780 : rowOK 780 = true := by decide +kernel
theorem row_781 : rowOK 781 = true := by decide +kernel
theorem row_782 : rowOK 782 = true := by decide +kernel
theorem row_783 : rowOK 783 = true := by decide +kernel

theorem batch_48 : ([768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_768, row_769, row_770, row_771, row_772, row_773, row_774, row_775, row_776, row_777, row_778, row_779, row_780, row_781, row_782, row_783]

end Holdout696.RightWindow143
