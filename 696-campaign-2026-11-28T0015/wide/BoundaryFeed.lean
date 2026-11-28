import RightPackets

namespace Holdout696.Wide

def activeCycle : List Nat := [5,7,8,9,10,11,12,13,14,15,16,17,18,6]

def holeBit (w : List Bool) (j : Nat) : Nat := if w.getD j false then 0 else 1

def boundaryFeed (i : Nat) : Nat :=
  let w := selected121 i
  let constant := if i = 12 then 0 else holeBit w 2
  constant + 2 * holeBit w 1 + 4 * holeBit w 0

def updateExterior (i value : Nat) : Nat :=
  (Nat.xor (Nat.xor value (value <<< 3)) (boundaryFeed i)) <<< recurrentGrowth i

theorem recurrent_turn_guard : ∀ i : Fin 19, 5 ≤ i.val →
    let w := selected121 i.val
    w.getD 0 false = true ∧
      (w.getD 1 false || w.getD 2 false) = (i.val != 12) := by
  decide +kernel

theorem forcing_constant : activeCycle.foldl (fun value i => updateExterior i value) 0 =
    0x1249048104b0 := by decide +kernel

theorem forcing_support :
    (List.range 45).filter (fun j => (0x1249048104b0 : Nat).testBit j) =
      [4,5,7,10,16,23,26,32,35,38,41,44] := by decide +kernel

#print axioms recurrent_turn_guard
#print axioms forcing_constant
#print axioms forcing_support

end Holdout696.Wide
