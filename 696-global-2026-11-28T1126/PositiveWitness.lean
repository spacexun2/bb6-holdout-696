import TapeEquiv
import RootTemplate

namespace Holdout696.PositiveWitness

open Holdout696.TripTransducer

inductive Variant where
  | base | predecessor | successor
  deriving DecidableEq

def seed (v : Variant) : Config :=
  let head : Int := -60
  let fixed : List Int := [head,-16,-9,3,4,7,19,92,95,101]
  let oneAt (p : Int) : Bool :=
    let farPair := 162 ≤ p && p ≤ 745 && (p-162)%97 ≤ 1
    !(fixed.contains p || farPair ||
      (v == .predecessor && p == -22) || (v != .successor && p == 10))
  ⟨[],(List.range 807).map (fun i => oneAt (head+Int.ofNat i)),.a,head,746⟩

def hole (k : TapeKey) (p : Int) : Bool :=
  if p < k.head then !(k.left.testBit (k.head-p-1).toNat)
  else !(k.right.testBit (p-k.head).toNat)

def lane (k : TapeKey) (tip : Int) (n : Nat) : Nat :=
  (List.range n).foldl (fun word i =>
    if hole k (tip-3*Int.ofNat i) then word + ((1:Nat) <<< i) else word) 0

def nextHole (k : TapeKey) (tip : Int) (gap : Nat) : Bool :=
  hole k tip && hole k (tip+Int.ofNat gap) && (List.range (gap-1)).all
    (fun i => !(hole k (tip+1+Int.ofNat i)))

def atA (k : TapeKey) (head : Int) : Bool :=
  k.state == .a && k.head == head && hole k head

def check (v : Variant) (t : Nat) (p : TapeKey → Bool) : Bool :=
  ((keyRun t (tapeKey (seed v))).map p).getD false

def oldRoot (k : TapeKey) : Bool :=
  atA k (-61) && lane k 0 5 == 0x19 && nextHole k (-16) 4 && nextHole k 0 7

def leftProjection (k : TapeKey) : Bool :=
  atA k (-68) && lane k (-19) 4 == 9 && nextHole k (-19) 7 &&
    (List.range 39).all (fun i => !(hole k (-67+Int.ofNat i))) &&
    lane k 0 5 == 0x1d && nextHole k 0 1

def newRoot (k : TapeKey) (gap : Nat) : Bool :=
  atA k (-69) && lane k (-3) 5 == 0x13 && nextHole k (-19) 4 &&
    nextHole k (-3) gap

def rightProjection (k : TapeKey) : Bool :=
  atA k (-72) && lane k (-3) 6 == 0x35 && lane k 19 7 == 0x47 &&
    hole k (-19) && hole k (-18) && nextHole k (-3) 4 &&
    nextHole k 19 64

def positiveCut (k : TapeKey) (leftTip : Int) (gap : Nat) : Bool :=
  atA k (-73) && lane k (-3) 5 == 0x15 && nextHole k leftTip gap

def finalFold (k : TapeKey) (leftTip : Int) (gap : Nat) : Bool :=
  atA k (-76) && lane k (-3) 6 == 0x3f && nextHole k leftTip gap &&
    nextHole k (-3) 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mainWitness :
    check .base 237 oldRoot = true ∧
    check .base 2466 leftProjection = true ∧ check .base 2705 (newRoot · 7) = true ∧
    check .base 4298 rightProjection = true ∧
    check .base 4489 (positiveCut · (-22) 7) = true ∧
    check .base 6474 (finalFold · (-22) 4) = true ∧
    check .base 6709 (fun k => atA k (-77) && nextHole k (-22) 1 &&
      nextHole k (-21) 22) = true ∧
    check .base 6903 (fun k => atA k (-79) && nextHole k (-31) 32) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem omittedNeighborChangesOutcome :
    check .successor 2472 leftProjection = true ∧
    check .successor 2711 (newRoot · 10) = true ∧
    check .predecessor 4256 rightProjection = true ∧
    check .predecessor 4447 (positiveCut · (-28) 13) = true ∧
    check .predecessor 6444 (finalFold · (-28) 10) = true := by
  decide +kernel

open Holdout696.Global

theorem lostProtectedMismatch :
    (0x19 : Nat).testBit 0 = template 2 0 ∧
    (0x19 : Nat).testBit 1 ≠ template 2 1 ∧
    (∀ i : Fin 5, (0x13 : Nat).testBit i.val = template 2 i.val) := by decide +kernel

theorem clockTwoSchedule {age retreat spacing : Nat}
    (ha : 0 < age) (hr : 0 < retreat) (hs : 0 < spacing)
    (clock : age + retreat + spacing = 3) :
    age = 1 ∧ retreat = 1 ∧ spacing = 1 := by omega

theorem minSpanAfterUnitOrderObstruction {n : Nat}
    (packed : n % 4 = 2) (notSingletonAncestor : n ≠ 2) : 6 ≤ n := by omega

#print axioms mainWitness
#print axioms omittedNeighborChangesOutcome
#print axioms lostProtectedMismatch
#print axioms clockTwoSchedule
#print axioms minSpanAfterUnitOrderObstruction

end Holdout696.PositiveWitness
