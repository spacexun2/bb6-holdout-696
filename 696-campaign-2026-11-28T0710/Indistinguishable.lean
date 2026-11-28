import Columns
import TapeEquiv

namespace Holdout696.PairedClocks

open Holdout696.TripTransducer

def aliasIncoming (altered : Bool) : Nat :=
  if altered then 0xfbfbfbebf3fbf3fffbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfb

def aliasSeed (altered : Bool) : Config :=
  let p := aliasIncoming altered
  let qTip := (-2 : Int)-3*(p.log2:Int)-4
  let head := qTip-24
  let leftWord := (List.range (-head).toNat).map (fun j =>
    let pos := head + Int.ofNat j
    let d := (-2 : Int)-pos
    !(pos==head || pos == -1 || pos==qTip || pos==qTip-12 ||
      (0≤d && d%3==0 && p.testBit (d.toNat/3))))
  ⟨[],leftWord ++ physicalBand 1031,.a,head,216⟩

def checkedKey (altered : Bool) (steps : Nat) : TapeKey :=
  let c := tapeKey (aliasSeed altered)
  (keyRun steps c).getD c

def keyHole (c : TapeKey) (p : Int) : Bool :=
  !(c.right.testBit (p-c.head).toNat)

def laneWord (c : TapeKey) (tip : Int) (span : Nat) : Nat :=
  ((List.range span).filterMap fun (i : Nat) =>
    if keyHole c (tip-3*(i:Int)) then some ((1:Nat) <<< i) else none).sum

def maskWeight (span word : Nat) : Nat :=
  ((List.range span).filter word.testBit).length

def foldSignature (span word : Nat) : Nat :=
  (List.range span).foldl (fun signature (i : Nat) =>
    if word.testBit i then signature ^^^ (1 <<< (i%9)) else signature) 0

def summary9 (span w : Nat) : Nat × Nat × Nat × Nat :=
  (maskWeight span w, w % 512, w >>> (span-9), foldSignature span w)

def resetObservation (altered : Bool) (steps : Nat) : Bool :=
  let key := checkedKey altered steps
  let word := laneWord key (-8) 87
  key.head == -292 && key.record == 216 && key.state == .a &&
    keyHole key (-266) && keyHole key (-267) && keyHole key (-8) && keyHole key 11 &&
    word == (if altered then 0x4303030f05030500030303 else 0x4303030303030303030303) &&
    summary9 87 word == (23,259,268,290)

def wallObservation (altered : Bool) (before after : Nat) : Bool :=
  let a := checkedKey altered before
  let b := checkedKey altered after
  let word := laneWord a (-8) 88
  a.head == -307 && b.head == -308 && a.record == 218 && b.record == 218 &&
    a.state == .a && b.state == .a && keyHole a (-273) && keyHole a (-269) &&
    !(keyHole a (-272) || keyHole a (-271) || keyHole a (-270)) &&
    keyHole a (-8) && keyHole a (-7) &&
    (word == ((1:Nat) <<< 88)-1) == !altered &&
    maskWeight 89 (laneWord b (-8) 89) == (if altered then 9 else 1)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem firstResetSameSummary :
    resetObservation false 685 = true ∧ resetObservation true 697 = true := by decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem sameSummaryDifferentNextWall :
    wallObservation false 9014 9661 = true ∧ wallObservation true 9038 9877 = true :=
  by decide +kernel

#print axioms run_respects_key
#print axioms firstResetSameSummary
#print axioms sameSummaryDifferentNextWall

end Holdout696.PairedClocks
