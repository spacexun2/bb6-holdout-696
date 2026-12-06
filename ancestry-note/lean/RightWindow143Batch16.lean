import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_256 : rowOK 256 = true := by decide +kernel
theorem row_257 : rowOK 257 = true := by decide +kernel
theorem row_258 : rowOK 258 = true := by decide +kernel
theorem row_259 : rowOK 259 = true := by decide +kernel
theorem row_260 : rowOK 260 = true := by decide +kernel
theorem row_261 : rowOK 261 = true := by decide +kernel
theorem row_262 : rowOK 262 = true := by decide +kernel
theorem row_263 : rowOK 263 = true := by decide +kernel
theorem row_264 : rowOK 264 = true := by decide +kernel
theorem row_265 : rowOK 265 = true := by decide +kernel
theorem row_266 : rowOK 266 = true := by decide +kernel
theorem row_267 : rowOK 267 = true := by decide +kernel
theorem row_268 : rowOK 268 = true := by decide +kernel
theorem row_269 : rowOK 269 = true := by decide +kernel
theorem row_270 : rowOK 270 = true := by decide +kernel
theorem row_271 : rowOK 271 = true := by decide +kernel

theorem batch_16 : ([256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_256, row_257, row_258, row_259, row_260, row_261, row_262, row_263, row_264, row_265, row_266, row_267, row_268, row_269, row_270, row_271]

end Holdout696.RightWindow143
