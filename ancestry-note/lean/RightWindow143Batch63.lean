import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_1008 : rowOK 1008 = true := by decide +kernel
theorem row_1009 : rowOK 1009 = true := by decide +kernel
theorem row_1010 : rowOK 1010 = true := by decide +kernel
theorem row_1011 : rowOK 1011 = true := by decide +kernel
theorem row_1012 : rowOK 1012 = true := by decide +kernel
theorem row_1013 : rowOK 1013 = true := by decide +kernel
theorem row_1014 : rowOK 1014 = true := by decide +kernel
theorem row_1015 : rowOK 1015 = true := by decide +kernel
theorem row_1016 : rowOK 1016 = true := by decide +kernel
theorem row_1017 : rowOK 1017 = true := by decide +kernel
theorem row_1018 : rowOK 1018 = true := by decide +kernel
theorem row_1019 : rowOK 1019 = true := by decide +kernel
theorem row_1020 : rowOK 1020 = true := by decide +kernel
theorem row_1021 : rowOK 1021 = true := by decide +kernel
theorem row_1022 : rowOK 1022 = true := by decide +kernel
theorem row_1023 : rowOK 1023 = true := by decide +kernel

theorem batch_63 : ([1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_1008, row_1009, row_1010, row_1011, row_1012, row_1013, row_1014, row_1015, row_1016, row_1017, row_1018, row_1019, row_1020, row_1021, row_1022, row_1023]

end Holdout696.RightWindow143
