import ProducerDonorData

namespace Holdout696.Ancestry

set_option maxRecDepth 10000
theorem part9 : stay 64 at9 = some at10 := by decide +kernel
theorem part10 : stay 64 at10 = some at11 := by decide +kernel
theorem part11 : stay 64 at11 = some at12 := by decide +kernel
theorem lastPart : visit 26 at12 = some (25, donorExit) := by decide +kernel

end Holdout696.Ancestry
