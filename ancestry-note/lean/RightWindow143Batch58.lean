import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_928 : rowOK 928 = true := by decide +kernel
theorem row_929 : rowOK 929 = true := by decide +kernel
theorem row_930 : rowOK 930 = true := by decide +kernel
theorem row_931 : rowOK 931 = true := by decide +kernel
theorem row_932 : rowOK 932 = true := by decide +kernel
theorem row_933 : rowOK 933 = true := by decide +kernel
theorem row_934 : rowOK 934 = true := by decide +kernel
theorem row_935 : rowOK 935 = true := by decide +kernel
theorem row_936 : rowOK 936 = true := by decide +kernel
theorem row_937 : rowOK 937 = true := by decide +kernel
theorem row_938 : rowOK 938 = true := by decide +kernel
theorem row_939 : rowOK 939 = true := by decide +kernel
theorem row_940 : rowOK 940 = true := by decide +kernel
theorem row_941 : rowOK 941 = true := by decide +kernel
theorem row_942 : rowOK 942 = true := by decide +kernel
theorem row_943 : rowOK 943 = true := by decide +kernel

theorem batch_58 : ([928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_928, row_929, row_930, row_931, row_932, row_933, row_934, row_935, row_936, row_937, row_938, row_939, row_940, row_941, row_942, row_943]

end Holdout696.RightWindow143
