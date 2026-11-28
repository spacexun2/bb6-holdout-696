import TapeEquiv

namespace Holdout696.GlobalReset

open Holdout696.TripTransducer

def seed : Config :=
  let head : Int := -106
  let oldWord : Nat := 0x1e001
  let fixedHoles : List Int := [head,-91,-85,4,10,13,19,28,31,92,95,101]
  let oneAt (p : Int) : Bool :=
    let d := 3-p
    let savedPair := p ≥ 162 && p ≤ 1521 && (p-162)%97 ≤ 1
    !(fixedHoles.contains p || savedPair ||
      (d ≥ 0 && d%3 == 0 && oldWord.testBit (d.toNat/3)))
  ⟨[],(List.range 1629).map (fun i => oneAt (head+Int.ofNat i)),.a,head,1522⟩

def hole (key : TapeKey) (p : Int) : Bool :=
  if p < key.head then !(key.left.testBit (key.head-p-1).toNat)
  else !(key.right.testBit (p-key.head).toNat)

def lane (key : TapeKey) (tip : Int) (span : Nat) : Nat :=
  (List.range span).foldl (fun word i =>
    if hole key (tip-3*Int.ofNat i) then word + ((1:Nat) <<< i) else word) 0

def nextHole (k : TapeKey) (tip : Int) (gap : Nat) : Bool :=
  hole k (tip+Int.ofNat gap) &&
    (List.range (gap-1)).all (fun i => !(hole k (tip+1+Int.ofNat i)))

def observation (start : Option TapeKey) (time : Nat) (test : TapeKey → Bool) : Bool :=
  ((start.bind (keyRun time)).map test).getD false

def rawSeed : Option TapeKey := some (tapeKey seed)

def rightRootCheck (k : TapeKey) (h tip : Int) (span word gap : Nat) : Bool :=
  k.state == .a && k.head == h && lane k tip span == word && nextHole k tip gap

set_option maxRecDepth 125000 in
set_option maxHeartbeats 0 in
theorem firstTwoRawRoots :
    observation rawSeed 397 (fun k =>
      rightRootCheck k (-107) 0 17 0x11001 10 && nextHole k (-85) 37) = true ∧
    observation rawSeed 4837 (fun k =>
      rightRootCheck k (-115) (-12) 17 0x10101 22 && nextHole k (-85) 25) = true := by
  decide +kernel

def packedCheck (k : TapeKey) : Bool :=
  k.state == .a && k.head == -129 && lane k (-12) 24 == 0xffffff &&
    hole k (-85) && nextHole k (-85) 4 && nextHole k (-12) 1

def singletonCheck (k : TapeKey) : Bool :=
  k.state == .a && k.head == -131 && hole k (-85) && hole k (-84) &&
    nextHole k (-84) 76

def consumedCheck (k : TapeKey) : Bool :=
  k.state == .a && k.head == -132 && nextHole k (-130) 122

set_option maxRecDepth 255000 in
set_option maxHeartbeats 0 in
theorem packedThenConsumed :
    observation rawSeed 27303 packedCheck = true ∧
    observation rawSeed 27589 singletonCheck = true ∧
    observation rawSeed 27686 consumedCheck = true := by
  decide +kernel

#print axioms run_respects_key
#print axioms firstTwoRawRoots
#print axioms packedThenConsumed

end Holdout696.GlobalReset
