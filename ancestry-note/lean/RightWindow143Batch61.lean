import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_976 : rowOK 976 = true := by decide +kernel
theorem row_977 : rowOK 977 = true := by decide +kernel
theorem row_978 : rowOK 978 = true := by decide +kernel
theorem row_979 : rowOK 979 = true := by decide +kernel
theorem row_980 : rowOK 980 = true := by decide +kernel
theorem row_981 : rowOK 981 = true := by decide +kernel
theorem row_982 : rowOK 982 = true := by decide +kernel
theorem row_983 : rowOK 983 = true := by decide +kernel
theorem row_984 : rowOK 984 = true := by decide +kernel
theorem row_985 : rowOK 985 = true := by decide +kernel
theorem row_986 : rowOK 986 = true := by decide +kernel
theorem row_987 : rowOK 987 = true := by decide +kernel
theorem row_988 : rowOK 988 = true := by decide +kernel
theorem row_989 : rowOK 989 = true := by decide +kernel
theorem row_990 : rowOK 990 = true := by decide +kernel
theorem row_991 : rowOK 991 = true := by decide +kernel

theorem batch_61 : ([976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 991].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_976, row_977, row_978, row_979, row_980, row_981, row_982, row_983, row_984, row_985, row_986, row_987, row_988, row_989, row_990, row_991]

end Holdout696.RightWindow143
