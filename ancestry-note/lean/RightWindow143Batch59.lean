import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_944 : rowOK 944 = true := by decide +kernel
theorem row_945 : rowOK 945 = true := by decide +kernel
theorem row_946 : rowOK 946 = true := by decide +kernel
theorem row_947 : rowOK 947 = true := by decide +kernel
theorem row_948 : rowOK 948 = true := by decide +kernel
theorem row_949 : rowOK 949 = true := by decide +kernel
theorem row_950 : rowOK 950 = true := by decide +kernel
theorem row_951 : rowOK 951 = true := by decide +kernel
theorem row_952 : rowOK 952 = true := by decide +kernel
theorem row_953 : rowOK 953 = true := by decide +kernel
theorem row_954 : rowOK 954 = true := by decide +kernel
theorem row_955 : rowOK 955 = true := by decide +kernel
theorem row_956 : rowOK 956 = true := by decide +kernel
theorem row_957 : rowOK 957 = true := by decide +kernel
theorem row_958 : rowOK 958 = true := by decide +kernel
theorem row_959 : rowOK 959 = true := by decide +kernel

theorem batch_59 : ([944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_944, row_945, row_946, row_947, row_948, row_949, row_950, row_951, row_952, row_953, row_954, row_955, row_956, row_957, row_958, row_959]

end Holdout696.RightWindow143
