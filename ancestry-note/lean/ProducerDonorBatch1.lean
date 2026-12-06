import ProducerDonorData

namespace Holdout696.Ancestry

set_option maxRecDepth 10000
theorem part3 : stay 64 at3 = some at4 := by decide +kernel
theorem part4 : stay 64 at4 = some at5 := by decide +kernel
theorem part5 : stay 64 at5 = some at6 := by decide +kernel

end Holdout696.Ancestry
