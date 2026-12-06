import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_880 : rowOK 880 = true := by decide +kernel
theorem row_881 : rowOK 881 = true := by decide +kernel
theorem row_882 : rowOK 882 = true := by decide +kernel
theorem row_883 : rowOK 883 = true := by decide +kernel
theorem row_884 : rowOK 884 = true := by decide +kernel
theorem row_885 : rowOK 885 = true := by decide +kernel
theorem row_886 : rowOK 886 = true := by decide +kernel
theorem row_887 : rowOK 887 = true := by decide +kernel
theorem row_888 : rowOK 888 = true := by decide +kernel
theorem row_889 : rowOK 889 = true := by decide +kernel
theorem row_890 : rowOK 890 = true := by decide +kernel
theorem row_891 : rowOK 891 = true := by decide +kernel
theorem row_892 : rowOK 892 = true := by decide +kernel
theorem row_893 : rowOK 893 = true := by decide +kernel
theorem row_894 : rowOK 894 = true := by decide +kernel
theorem row_895 : rowOK 895 = true := by decide +kernel

theorem batch_55 : ([880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_880, row_881, row_882, row_883, row_884, row_885, row_886, row_887, row_888, row_889, row_890, row_891, row_892, row_893, row_894, row_895]

end Holdout696.RightWindow143
