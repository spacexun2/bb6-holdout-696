import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_288 : rowOK 288 = true := by decide +kernel
theorem row_289 : rowOK 289 = true := by decide +kernel
theorem row_290 : rowOK 290 = true := by decide +kernel
theorem row_291 : rowOK 291 = true := by decide +kernel
theorem row_292 : rowOK 292 = true := by decide +kernel
theorem row_293 : rowOK 293 = true := by decide +kernel
theorem row_294 : rowOK 294 = true := by decide +kernel
theorem row_295 : rowOK 295 = true := by decide +kernel
theorem row_296 : rowOK 296 = true := by decide +kernel
theorem row_297 : rowOK 297 = true := by decide +kernel
theorem row_298 : rowOK 298 = true := by decide +kernel
theorem row_299 : rowOK 299 = true := by decide +kernel
theorem row_300 : rowOK 300 = true := by decide +kernel
theorem row_301 : rowOK 301 = true := by decide +kernel
theorem row_302 : rowOK 302 = true := by decide +kernel
theorem row_303 : rowOK 303 = true := by decide +kernel

theorem batch_18 : ([288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_288, row_289, row_290, row_291, row_292, row_293, row_294, row_295, row_296, row_297, row_298, row_299, row_300, row_301, row_302, row_303]

end Holdout696.RightWindow143
