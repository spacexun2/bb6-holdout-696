import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_400 : rowOK 400 = true := by decide +kernel
theorem row_401 : rowOK 401 = true := by decide +kernel
theorem row_402 : rowOK 402 = true := by decide +kernel
theorem row_403 : rowOK 403 = true := by decide +kernel
theorem row_404 : rowOK 404 = true := by decide +kernel
theorem row_405 : rowOK 405 = true := by decide +kernel
theorem row_406 : rowOK 406 = true := by decide +kernel
theorem row_407 : rowOK 407 = true := by decide +kernel
theorem row_408 : rowOK 408 = true := by decide +kernel
theorem row_409 : rowOK 409 = true := by decide +kernel
theorem row_410 : rowOK 410 = true := by decide +kernel
theorem row_411 : rowOK 411 = true := by decide +kernel
theorem row_412 : rowOK 412 = true := by decide +kernel
theorem row_413 : rowOK 413 = true := by decide +kernel
theorem row_414 : rowOK 414 = true := by decide +kernel
theorem row_415 : rowOK 415 = true := by decide +kernel

theorem batch_25 : ([400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_400, row_401, row_402, row_403, row_404, row_405, row_406, row_407, row_408, row_409, row_410, row_411, row_412, row_413, row_414, row_415]

end Holdout696.RightWindow143
