import Std

namespace Rule102

def sweep6 (word : BitVec 6) : BitVec 6 := word ^^^ (word <<< 1)

def passes : Nat → BitVec 6 → BitVec 6
  | 0, w => w
  | n+1, w => passes n (sweep6 w)

theorem period8 (v : Fin 64) : passes 8 (BitVec.ofNat 6 v.val) = BitVec.ofNat 6 v.val := by
  revert v
  decide +kernel

#print axioms period8

end Rule102

