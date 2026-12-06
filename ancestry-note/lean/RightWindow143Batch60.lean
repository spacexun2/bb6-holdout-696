import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_960 : rowOK 960 = true := by decide +kernel
theorem row_961 : rowOK 961 = true := by decide +kernel
theorem row_962 : rowOK 962 = true := by decide +kernel
theorem row_963 : rowOK 963 = true := by decide +kernel
theorem row_964 : rowOK 964 = true := by decide +kernel
theorem row_965 : rowOK 965 = true := by decide +kernel
theorem row_966 : rowOK 966 = true := by decide +kernel
theorem row_967 : rowOK 967 = true := by decide +kernel
theorem row_968 : rowOK 968 = true := by decide +kernel
theorem row_969 : rowOK 969 = true := by decide +kernel
theorem row_970 : rowOK 970 = true := by decide +kernel
theorem row_971 : rowOK 971 = true := by decide +kernel
theorem row_972 : rowOK 972 = true := by decide +kernel
theorem row_973 : rowOK 973 = true := by decide +kernel
theorem row_974 : rowOK 974 = true := by decide +kernel
theorem row_975 : rowOK 975 = true := by decide +kernel

theorem batch_60 : ([960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_960, row_961, row_962, row_963, row_964, row_965, row_966, row_967, row_968, row_969, row_970, row_971, row_972, row_973, row_974, row_975]

end Holdout696.RightWindow143
