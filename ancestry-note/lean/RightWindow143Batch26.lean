import RightWindow143Data

namespace Holdout696.RightWindow143

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem row_416 : rowOK 416 = true := by decide +kernel
theorem row_417 : rowOK 417 = true := by decide +kernel
theorem row_418 : rowOK 418 = true := by decide +kernel
theorem row_419 : rowOK 419 = true := by decide +kernel
theorem row_420 : rowOK 420 = true := by decide +kernel
theorem row_421 : rowOK 421 = true := by decide +kernel
theorem row_422 : rowOK 422 = true := by decide +kernel
theorem row_423 : rowOK 423 = true := by decide +kernel
theorem row_424 : rowOK 424 = true := by decide +kernel
theorem row_425 : rowOK 425 = true := by decide +kernel
theorem row_426 : rowOK 426 = true := by decide +kernel
theorem row_427 : rowOK 427 = true := by decide +kernel
theorem row_428 : rowOK 428 = true := by decide +kernel
theorem row_429 : rowOK 429 = true := by decide +kernel
theorem row_430 : rowOK 430 = true := by decide +kernel
theorem row_431 : rowOK 431 = true := by decide +kernel

theorem batch_26 : ([416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431].all rowOK) = true := by
  simp only [List.all_cons, List.all_nil, Bool.true_and, row_416, row_417, row_418, row_419, row_420, row_421, row_422, row_423, row_424, row_425, row_426, row_427, row_428, row_429, row_430, row_431]

end Holdout696.RightWindow143
