import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_864 : rowOK 864 = true := by decide +kernel
theorem row_865 : rowOK 865 = true := by decide +kernel
theorem row_866 : rowOK 866 = true := by decide +kernel
theorem row_867 : rowOK 867 = true := by decide +kernel
theorem row_868 : rowOK 868 = true := by decide +kernel
theorem row_869 : rowOK 869 = true := by decide +kernel
theorem row_870 : rowOK 870 = true := by decide +kernel
theorem row_871 : rowOK 871 = true := by decide +kernel
theorem row_872 : rowOK 872 = true := by decide +kernel
theorem row_873 : rowOK 873 = true := by decide +kernel
theorem row_874 : rowOK 874 = true := by decide +kernel
theorem row_875 : rowOK 875 = true := by decide +kernel
theorem row_876 : rowOK 876 = true := by decide +kernel
theorem row_877 : rowOK 877 = true := by decide +kernel
theorem row_878 : rowOK 878 = true := by decide +kernel
theorem row_879 : rowOK 879 = true := by decide +kernel

theorem batch_54 : ([864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_864, row_865, row_866, row_867, row_868, row_869, row_870, row_871, row_872, row_873, row_874, row_875, row_876, row_877, row_878, row_879]

end Holdout696.RightWindow143
