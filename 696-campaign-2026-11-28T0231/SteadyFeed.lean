import WideBand96
import BandExtension

namespace Holdout696.PairedClocks

open Holdout696.Wide
open BandExtension

def mainAfter : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => mainAfter n (row96 i).main

theorem mainAfter_succ_end (n i : Nat) :
    mainAfter (n+1) i = (row96 (mainAfter n i)).main := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simpa only [mainAfter] using ih (row96 i).main

def sourceCycle : List Nat := (List.range 31).map (fun n => mainAfter n 1007)

def pulseInput (i : Nat) : Nat := ((row96 i).mask >>> 93) % 8

def pulseGrowth (i : Nat) : Nat :=
  if (firstPair96 (row96 i).mask).isNone then recurrentGrowth (row96 i).phase else 0

def pulsePacket (i : Nat) : Nat :=
  if pulseGrowth i = 2 then releasePacket96 (row96 i).phase (row96 i).mask else 0

def fartherUpdate (i value : Nat) : Nat :=
  Nat.xor ((Nat.xor (Nat.xor value (value <<< 3)) (pulseInput i)) <<< pulseGrowth i)
    (pulsePacket i)

def nextOuter (i : Nat) (old : Bool) : Bool :=
  if pulseGrowth i = 0 then xor old ((pulseInput i).testBit 0) else (pulsePacket i).testBit 0

def SourceGuard (i : Nat) (outer : Bool) : Prop :=
  i ∈ sourceCycle ∧ ((row96 i).phase = 6 → outer = false)

instance (i : Nat) (b : Bool) : Decidable (SourceGuard i b) := by unfold SourceGuard; infer_instance

/-- For each canonical state and each admissible outside bit, the main move
    preserves the guard and a physical fringe move is impossible. -/
def portStepCheck (i : Nat) : Prop :=
  (row96 i).rank = 0 ∧
  ((firstPair96 (row96 i).mask).getD 0 ≤ 94) ∧
  ∀ b : Bool, ((row96 i).phase = 6 → b = false) →
    SourceGuard (row96 i).main (nextOuter i b) ∧
      ((row96 i).fringe.isSome = true → b = false)

instance (i : Nat) : Decidable (portStepCheck i) := by unfold portStepCheck; infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem allPortSteps : sourceCycle.all (fun i => decide (portStepCheck i)) = true := by
  decide +kernel

theorem sourceCutDepth {i : Nat} (h : i ∈ sourceCycle) :
    (firstPair96 (row96 i).mask).getD 0 ≤ 94 :=
  (of_decide_eq_true (List.all_eq_true.mp allPortSteps i h) : portStepCheck i).2.1

theorem sourceStep {i : Nat} {b : Bool} (h : SourceGuard i b) :
    SourceGuard (row96 i).main (nextOuter i b) ∧
      ((row96 i).fringe.isSome = true → b = false) := by
  have row : portStepCheck i := of_decide_eq_true (List.all_eq_true.mp allPortSteps i h.1)
  exact row.2.2 b h.2

inductive OuterHop : (Nat × Bool) → (Nat × Bool) → Prop
  | main (i : Nat) (b : Bool) : OuterHop (i,b) ((row96 i).main,nextOuter i b)
  | fringe {i j : Nat} : (row96 i).fringe = some j → OuterHop (i,true) (j,false)
  | clear (i : Nat) (b : Bool) : OuterHop (i,b) (i,false)
  | idle (i : Nat) (b : Bool) : OuterHop (i,b) (i,b)

theorem noPhysicalFringe {s t : Nat × Bool} (h : SourceGuard s.1 s.2) (move : OuterHop s t) :
    SourceGuard t.1 t.2 ∧ (t.1 = s.1 ∨ t.1 = (row96 s.1).main) := by
  cases move with
  | main => exact ⟨(sourceStep h).1,Or.inr rfl⟩
  | @fringe i _ f =>
    have present : (row96 i).fringe.isSome = true := by simp [f]
    have impossible : true = false := (sourceStep h).2 present
    contradiction
  | clear => exact ⟨⟨h.1,fun _ => rfl⟩,Or.inl rfl⟩
  | idle => exact ⟨h,Or.inl rfl⟩

inductive OuterPath : Nat → (Nat × Bool) → (Nat × Bool) → Prop
  | empty (s) : OuterPath 0 s s
  | extend {n s t u} : OuterPath n s t → OuterHop t u →
      OuterPath (n + if t.1 = u.1 then 0 else 1) s u

/-- No schedule of exterior-only waits changes the sequence of source rows. -/
theorem canonicalPath {n : Nat} {s u : Nat × Bool} (path : OuterPath n s u)
    (start : SourceGuard s.1 s.2) : SourceGuard u.1 u.2 ∧ u.1 = mainAfter n s.1 := by
  induction path with
  | empty => exact ⟨start,rfl⟩
  | @extend n s t u _ hop ih =>
    have previous := ih start
    obtain ⟨next, position⟩ := noPhysicalFringe previous.1 hop
    refine ⟨next,?_⟩
    by_cases unchanged : t.1 = u.1
    · rw [ite_eq_left unchanged,Nat.add_zero,← unchanged]
      exact previous.2
    · have moved := position.resolve_left (Ne.symm unchanged)
      rw [ite_eq_right unchanged,mainAfter_succ_end,← previous.2,moved]

theorem entersCanonicalAfter18 {n j : Nat} (path : BandPath n 0 j) (large : 955 ≤ n)
    (phase : (row96 j).phase = 18) (b : Bool) : SourceGuard (row96 j).main (nextOuter j b) := by
  rw [settledEighteen_at_index path large phase]
  cases b <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem cycleData : mainAfter 31 1007 = 1007 ∧ sourceCycle.Nodup ∧
    (sourceCycle.filter (fun i => (firstPair96 (row96 i).mask).isNone)).length = 14 ∧
    (sourceCycle.map pulseGrowth).sum = 4 ∧
    sourceCycle.foldl (fun value i => fartherUpdate i value) 0 = 0x20100804820000122cb4c02 ∧
    pulsePacket 1033 = 0 ∧ pulsePacket 1006 = 2 := by decide +kernel

theorem pulse_opens_prefix {n a b : Nat} (h : sameBelow n a b) (i : Nat) :
    sameBelow (n+pulseGrowth i) (fartherUpdate i a) (fartherUpdate i b) := by
  unfold fartherUpdate
  exact xor_sameBelow
    (shift_opens_prefix (xor_sameBelow (xor_sameBelow h (shift_sameBelow h 3)) (fun _ _ => rfl))
      (pulseGrowth i)) (fun _ _ => rfl)

theorem fold_opens_prefix (events : List Nat) {n a b : Nat} (h : sameBelow n a b) :
    sameBelow (n+(events.map pulseGrowth).sum)
      (events.foldl (fun v i => fartherUpdate i v) a)
      (events.foldl (fun v i => fartherUpdate i v) b) := by
  induction events generalizing n a b with
  | nil => simpa using h
  | cons i rest ih =>
    simpa only [List.map_cons,List.sum_cons,List.foldl_cons,Nat.add_assoc] using ih (pulse_opens_prefix h i)

def periods : Nat → Nat → Nat
  | 0,v => v
  | k+1,v => periods k (sourceCycle.foldl (fun x i => fartherUpdate i x) v)

theorem period_opens_prefix (k : Nat) {n a b : Nat} (h : sameBelow n a b) :
    sameBelow (n+4*k) (periods k a) (periods k b) := by
  induction k generalizing n a b with
  | zero => simpa [periods] using h
  | succ k ih =>
    have pulse := fold_opens_prefix sourceCycle h
    rw [cycleData.2.2.2.1] at pulse
    have he : n+4+4*k=n+4*(k+1) := by omega
    simpa only [he,periods] using ih pulse

theorem silent_periods_force_an_outer_pair (v : Nat) :
    (periods 3 v).testBit 8 = true ∧ (periods 3 v).testBit 9 = true := by
  have empty : sameBelow 0 v 0 := by intro j hj; omega
  have forced := period_opens_prefix 3 empty
  have b8 : (periods 3 0).testBit 8 = true := by decide +kernel
  have b9 : (periods 3 0).testBit 9 = true := by decide +kernel
  exact ⟨(forced 8 (by decide)).trans b8,(forced 9 (by decide)).trans b9⟩

def leavesOnShallow (i : Nat) : Bool :=
  let v := (row96 i).mask
  match firstPair96 v with
  | none => false
  | some d =>
      let extent := 3*((96-d)/3)
      (List.range (extent+1)).all (fun t => v.testBit (d-1+t) == (t%3 == 0))

def leavesOnGrowth (i : Nat) : Bool :=
  let v := (row96 i).mask
  (List.range (pulseGrowth i)).any fun j =>
    if v.testBit (95-j) then
      match ((List.range (95-j)).reverse).find? v.testBit with
      | none => true
      | some next => (95-j-next)%3 != 0
    else false

def holesAtOutlet (i n : Nat) : List Nat :=
  (List.range n).filter (fun j => (row96 i).mask.testBit (95-j))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem outgoingBlockData :
    sourceCycle.filter leavesOnShallow = [1025] ∧
    sourceCycle.filter leavesOnGrowth = [] ∧
    (row96 1025).phase = 15 ∧ firstPair96 (row96 1025).mask = some 86 ∧
    holesAtOutlet 1025 15 = [1,4,7,10,11,14] := by decide +kernel

theorem outletGeometry (r : Nat) (h : 4 ≤ r) :
    (10-3*(r:Int) < 0) ∧ 14-(10-3*(r:Int)) = 1+3*((r:Int)+1) := by omega

#print axioms noPhysicalFringe
#print axioms canonicalPath
#print axioms sourceCutDepth
#print axioms entersCanonicalAfter18
#print axioms cycleData
#print axioms period_opens_prefix
#print axioms silent_periods_force_an_outer_pair
#print axioms outgoingBlockData
#print axioms outletGeometry

end Holdout696.PairedClocks
