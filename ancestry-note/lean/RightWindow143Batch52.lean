import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_832 : rowOK 832 = true := by decide +kernel
theorem row_833 : rowOK 833 = true := by decide +kernel
theorem row_834 : rowOK 834 = true := by decide +kernel
theorem row_835 : rowOK 835 = true := by decide +kernel
theorem row_836 : rowOK 836 = true := by decide +kernel
theorem row_837 : rowOK 837 = true := by decide +kernel
theorem row_838 : rowOK 838 = true := by decide +kernel
theorem row_839 : rowOK 839 = true := by decide +kernel
theorem row_840 : rowOK 840 = true := by decide +kernel
theorem row_841 : rowOK 841 = true := by decide +kernel
theorem row_842 : rowOK 842 = true := by decide +kernel
theorem row_843 : rowOK 843 = true := by decide +kernel
theorem row_844 : rowOK 844 = true := by decide +kernel
theorem row_845 : rowOK 845 = true := by decide +kernel
theorem row_846 : rowOK 846 = true := by decide +kernel
theorem row_847 : rowOK 847 = true := by decide +kernel

theorem batch_52 : ([832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_832, row_833, row_834, row_835, row_836, row_837, row_838, row_839, row_840, row_841, row_842, row_843, row_844, row_845, row_846, row_847]

end Holdout696.RightWindow143
