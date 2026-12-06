import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_208 : rowOK 208 = true := by decide +kernel
theorem row_209 : rowOK 209 = true := by decide +kernel
theorem row_210 : rowOK 210 = true := by decide +kernel
theorem row_211 : rowOK 211 = true := by decide +kernel
theorem row_212 : rowOK 212 = true := by decide +kernel
theorem row_213 : rowOK 213 = true := by decide +kernel
theorem row_214 : rowOK 214 = true := by decide +kernel
theorem row_215 : rowOK 215 = true := by decide +kernel
theorem row_216 : rowOK 216 = true := by decide +kernel
theorem row_217 : rowOK 217 = true := by decide +kernel
theorem row_218 : rowOK 218 = true := by decide +kernel
theorem row_219 : rowOK 219 = true := by decide +kernel
theorem row_220 : rowOK 220 = true := by decide +kernel
theorem row_221 : rowOK 221 = true := by decide +kernel
theorem row_222 : rowOK 222 = true := by decide +kernel
theorem row_223 : rowOK 223 = true := by decide +kernel

theorem batch_13 : ([208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_208, row_209, row_210, row_211, row_212, row_213, row_214, row_215, row_216, row_217, row_218, row_219, row_220, row_221, row_222, row_223]

end Holdout696.RightWindow143
