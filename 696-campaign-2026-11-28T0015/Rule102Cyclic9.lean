import Std

namespace Rule102

def rotate9 (v : BitVec 9) : BitVec 9 := (v <<< 1) ||| (v >>> 8)

def cyclicSweep (v : BitVec 9) : BitVec 9 := v ^^^ rotate9 v

def cyclicPasses : Nat → BitVec 9 → BitVec 9
  | 0, w => w
  | n+1, w => cyclicPasses n (cyclicSweep w)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem cyclic64 (a : Fin 512) :
    cyclicPasses 64 (BitVec.ofNat 9 a.val) = cyclicSweep (BitVec.ofNat 9 a.val) := by
  revert a
  decide +kernel

theorem cyclic63_after_one (a : Fin 512) :
    cyclicPasses 63 (cyclicSweep (BitVec.ofNat 9 a.val)) =
      cyclicSweep (BitVec.ofNat 9 a.val) := cyclic64 a

theorem cyclic_add (a b : Nat) (w : BitVec 9) :
    cyclicPasses (a+b) w = cyclicPasses b (cyclicPasses a w) := by
  induction a generalizing w with
  | zero => simp [cyclicPasses]
  | succ a ih =>
    rw [Nat.succ_add]
    change cyclicPasses (a+b) (cyclicSweep w) = cyclicPasses b (cyclicPasses a (cyclicSweep w))
    exact ih (cyclicSweep w)

theorem cyclic_chunks (k : Nat) (a : Fin 512) :
    cyclicPasses (63*k) (cyclicSweep (BitVec.ofNat 9 a.val)) =
      cyclicSweep (BitVec.ofNat 9 a.val) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, cyclic_add, ih, cyclic63_after_one]

theorem cyclic_reduce (n : Nat) (a : Fin 512) :
    cyclicPasses (n+1) (BitVec.ofNat 9 a.val) =
      cyclicPasses (n%63+1) (BitVec.ofNat 9 a.val) := by
  have hn : n = 63*(n/63)+n%63 := by omega
  change cyclicPasses n (cyclicSweep (BitVec.ofNat 9 a.val)) =
    cyclicPasses (n%63) (cyclicSweep (BitVec.ofNat 9 a.val))
  calc
    _ = cyclicPasses (63*(n/63)+n%63) (cyclicSweep (BitVec.ofNat 9 a.val)) :=
      congrArg (fun t => cyclicPasses t (cyclicSweep (BitVec.ofNat 9 a.val))) hn
    _ = _ := by rw [cyclic_add, cyclic_chunks]

/-- The folded mask of an unbroken run of holes. -/
def solid9 : Nat → BitVec 9
  | 0 => 0
  | n+1 => (rotate9 (solid9 n)) ^^^ 1

theorem solid_period (n : Nat) : solid9 (n+18) = solid9 n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Nat.succ_add]
    change (rotate9 (solid9 (n+18))) ^^^ 1 = (rotate9 (solid9 n)) ^^^ 1
    rw [ih]

theorem solid_reduce (n : Nat) : solid9 n = solid9 (n%18) := by
  have h (r k : Nat) : solid9 (r+18*k) = solid9 r := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, solid_period, ih]
  have hn : n = n%18+18*(n/18) := by omega
  calc
    solid9 n = solid9 (n%18+18*(n/18)) := congrArg solid9 hn
    _ = solid9 (n%18) := h (n%18) (n/18)

def projectedMismatch (passes span : Nat) (w : BitVec 9) : Prop :=
  cyclicPasses passes w ≠ solid9 (span+passes)

/-- A full pass advances the signature and reduces the remaining clock by
    one. The projected comparison at the eventual turn is exactly unchanged. -/
theorem mismatch_after_pass (remaining span : Nat) (w : BitVec 9) :
    projectedMismatch (remaining+1) span w ↔
      projectedMismatch remaining (span+1) (cyclicSweep w) := by
  have h : span+(remaining+1) = (span+1)+remaining := by omega
  simp [projectedMismatch, cyclicPasses, h]

#print axioms cyclic63_after_one
#print axioms cyclic_reduce
#print axioms solid_reduce
#print axioms mismatch_after_pass

end Rule102

