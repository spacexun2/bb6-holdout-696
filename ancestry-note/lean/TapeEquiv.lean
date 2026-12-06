import TapeParse

namespace Holdout696.TripTransducer

def bitValue (b : Bool) : Nat := if b then 1 else 0

/-- This key forgets only explicit trailing blanks. The first list cell is
    the least significant bit. -/
def cellsKey : List Bool → Nat
  | [] => 0
  | b :: rest => bitValue b + 2*cellsKey rest

theorem key_read (w : List Bool) : (cellsKey w % 2 == 1) = w.headD false := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [cellsKey, bitValue] <;> omega

theorem key_tail (w : List Bool) : cellsKey w / 2 = cellsKey w.tail := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [cellsKey, bitValue] <;> omega

theorem key_append_blanks (w : List Bool) (n : Nat) :
    cellsKey (w ++ List.replicate n false) = cellsKey w := by
  induction w with
  | nil =>
    simp
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, cellsKey, bitValue, ih]
  | cons a rest ih => simp [cellsKey, ih]

structure TapeKey where
  left : Nat
  right : Nat
  state : State
  head : Int
  record : Int

def tapeKey (c : Config) : TapeKey :=
  ⟨cellsKey c.left,cellsKey c.right,c.state,c.head,c.rightRecord⟩

def keyStep (c : TapeKey) : Option TapeKey := do
  let a ← rule c.state (c.right%2 == 1)
  match a.move with
  | .left =>
    let r := bitValue (c.left%2 == 1) + 2*(bitValue a.write + 2*(c.right/2))
    return ⟨c.left/2,r,a.next,c.head-1,c.record⟩
  | .right =>
    return ⟨bitValue a.write+2*c.left,c.right/2,a.next,c.head+1,max c.record (c.head+1)⟩

theorem step_respects_key (c : Config) : (step c).map tapeKey = keyStep (tapeKey c) := by
  cases c with
  | mk l r q h rec =>
    cases hs : rule q (r.headD false) with
    | none => simp only [step,keyStep,tapeKey,key_read,hs]; rfl
    | some a =>
      cases a with
      | mk w dir nq =>
        cases dir <;> simp only [step,keyStep,tapeKey,key_read,hs,Bind.bind] <;>
          simp [tapeKey, cellsKey, ← key_tail]

def keyRun : Nat → TapeKey → Option TapeKey
  | 0, c => some c
  | n+1, c => (keyStep c).bind (keyRun n)

theorem run_respects_key (n : Nat) (c : Config) :
    (run n c).map tapeKey = keyRun n (tapeKey c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := (step_respects_key c).symm
    cases hs : step c with
    | none =>
      rw [hs] at h
      simp [run,keyRun,hs,h]
    | some next =>
      rw [hs] at h
      simpa [run,keyRun,hs,h] using ih next

theorem no_extra_blanks_in_key (w l : List Bool) (h r : Int) :
    tapeKey (atHead .a h r l (false::w)) =
      tapeKey (atHead .a h r l (false::(w++[false,false]))) := by
  have hkey := key_append_blanks w 2
  change cellsKey (w++[false,false]) = cellsKey w at hkey
  simp [tapeKey,atHead,cellsKey,hkey]

theorem transfer_run {a b result : Config} {n : Nat}
    (hab : tapeKey a = tapeKey b) (h : run n b = some result) :
    ∃ target, run n a = some target ∧ tapeKey target = tapeKey result := by
  have k := run_respects_key n a
  rw [hab, ← run_respects_key, h] at k
  cases ha : run n a with
  | none => simp [ha] at k
  | some target => exact ⟨target,rfl,by simpa [ha] using k⟩

/-- Every fresh left start has a finite return or an actual F0. The
    conclusion applies to the original implicit-blank zipper. -/
theorem fresh_trip_ends (w l : List Bool) (h r : Int) :
    let start := atHead .a h r l (false::w)
    (∃ n next, run n start = some next ∧ next.state = .a ∧ next.head = h-1) ∨
    (∃ n stop, run n start = some stop ∧ stop.state = .f ∧
      stop.right.headD false = false ∧ step stop = none) := by
  have hkey := no_extra_blanks_in_key w l h r
  rcases fresh_run_stops_or_returns w l h r with ⟨n,ret,hr,hq,hh⟩ | ⟨n,bad,hr,hq,hbit,hh⟩
  · obtain ⟨target,ht,hk⟩ := transfer_run hkey hr
    exact Or.inl ⟨n,target,ht,(congrArg TapeKey.state hk).trans hq,(congrArg TapeKey.head hk).trans hh⟩
  · obtain ⟨stop,hs,ht⟩ := transfer_run hkey hr
    have hState := (congrArg TapeKey.state ht).trans hq
    have hBits : stop.right.headD false = bad.right.headD false := by
      rw [← key_read stop.right, ← key_read bad.right]
      exact congrArg (fun k => k.right%2 == 1) ht
    have hNone : step stop = none := by
      have hStep := step_respects_key stop
      rw [ht, ← step_respects_key, hh] at hStep
      cases hst : step stop <;> simp [hst] at hStep ⊢
    exact Or.inr ⟨n,stop,hs,hState,hBits.trans hbit,hNone⟩

/-- An inductive set of safe complete-trip returns supplies arbitrarily
    long raw prefixes. This is the remaining use of the left invariant. -/
theorem raw_forever_of_trip_returns (invariant : Config → Prop)
    (advance : ∀ c, invariant c →
      ∃ k next, 0 < k ∧ run k c = some next ∧ invariant next)
    {start : Config} (hstart : invariant start) (n : Nat) :
    ∃ next, run n start = some next := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    obtain ⟨k, mid, hk, hmid, hm⟩ := advance start hstart
    by_cases h : n ≤ k
    · have decomp : k = n+(k-n) := by omega
      rw [decomp, run_add, Option.bind_eq_some_iff] at hmid
      obtain ⟨checkpoint, hpre, _⟩ := hmid
      exact ⟨checkpoint,hpre⟩
    · have decomp : n = k+(n-k) := by omega
      obtain ⟨finish,hf⟩ := ih (n-k) (by omega) hm
      rw [decomp,run_add,hmid]
      exact ⟨finish,hf⟩

#print axioms fresh_trip_ends
#print axioms raw_forever_of_trip_returns

end Holdout696.TripTransducer

