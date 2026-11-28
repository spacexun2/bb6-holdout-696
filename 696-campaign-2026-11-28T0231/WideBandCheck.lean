import WideBand96Data

namespace Holdout696.PairedClocks

open Holdout696.Wide

def row96 (i : Nat) : BandRow := band96RowLookup i

def key96 (i : Nat) : Nat × Nat := ((row96 i).phase,(row96 i).mask)

def firstPair96 (m : Nat) : Option Nat :=
  let both := m &&& (m >>> 1)
  if both = 0 then none else some (both.log2+2)

def checkGaps96 (previous mask : Nat) : Nat -> Bool
  | 0 => mask = 0
  | fuel+1 =>
    if mask = 0 then true else
      let bit := mask &&& (2^96-mask)
      let next := bit.log2+1
      (next-previous)%3 != 2 && checkGaps96 next (Nat.xor mask bit) fuel

def oriented96 (phase m : Nat) : Bool :=
  let first := (nextZero (selected121 phase) 0).getD 121
  let bit := m &&& (2^96-m)
  if m = 0 then true else
    let firstExterior := bit.log2+1
    (firstExterior+first)%3 != 2 && checkGaps96 firstExterior (Nat.xor m bit) 95

def primary96 (s : Nat × Nat) : Nat × Nat :=
  let (phase,m) := s
  match firstPair96 m with
  | none => (recurrentNext phase,updateExterior phase m % (2^96))
  | some d =>
      let high := (m >>> (d-1)) <<< (d-1)
      (phase, Nat.xor (Nat.xor m (3 <<< (d-2))) (high <<< 3) % (2^96))

def fringe96 (s : Nat × Nat) : Option (Nat × Nat) :=
  if s.2.testBit 95 then some (s.1,Nat.xor s.2 (1 <<< 95)) else none

def goodArc (src dst : Nat) (target : Nat × Nat) : Prop :=
  dst < 1036 ∧ key96 dst = target ∧ (row96 dst).rank ≤ (row96 src).rank-1

instance (src dst : Nat) (target : Nat × Nat) : Decidable (goodArc src dst target) := by
  unfold goodArc
  infer_instance

def goodFringe (i : Nat) : Prop :=
  match (row96 i).fringe, fringe96 (key96 i) with
  | some j, some s => goodArc i j s
  | none, none => True
  | _, _ => False

instance (i : Nat) : Decidable (goodFringe i) := by
  unfold goodFringe
  split <;> infer_instance

def rowOk96 (i : Nat) : Prop :=
  let r := row96 i
  5 ≤ r.phase ∧ r.phase < 19 ∧ r.mask < 2^96 ∧ oriented96 r.phase r.mask = true ∧
    goodArc i r.main (primary96 (key96 i)) ∧ goodFringe i ∧
    (r.rank = 0 → firstPair96 r.mask = none →
      r.mask % (2^95) = band96ActiveMasks.getD (r.phase-5) 0)

instance (i : Nat) : Decidable (rowOk96 i) := by
  unfold rowOk96
  infer_instance

def batch96 (k : Nat) : Bool :=
  (List.range 28).all fun j =>
    let i := 28*k+j
    if i < 1036 then decide (rowOk96 i) else true

end Holdout696.PairedClocks
