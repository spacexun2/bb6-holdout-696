import Anchor119

namespace Holdout696

def blank : Config := ⟨[], [], .a, 0, 0⟩

/-- A tail-recursive evaluator for the finite blank-tape prefix. -/
def execFast : Nat → Config → Option Config
  | 0, c => some c
  | n + 1, c =>
    match step c with
    | none => none
    | some c' => execFast n c'

theorem execFast_eq (n : Nat) (c : Config) : execFast n c = run n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => cases hs : step c <;> simp [execFast, run, hs, ih]

def tail100 (c : Config) : List Bool :=
  let offset := (c.rightRecord - c.head - 99).toNat
  (List.range 100).map (fun j => c.right.getD (offset + j) false)

def anchorSnapshot (c : Config) : State × Int × Int × List Bool :=
  (c.state, c.head, c.rightRecord, tail100 c)

def expectedAnchor : State × Int × Int × List Bool :=
  (.a, -2114, 115, window ⟨0, by decide⟩)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem finish100 :
    (List.range 100).map (fun j => AnchorTrips.finish.cells.getD (2130+j) false) =
      window ⟨0, by decide⟩ := by
  decide +kernel

theorem anchor_check :
    (execFast 2594120 blank).map anchorSnapshot = some expectedAnchor := by
  obtain ⟨c,hr,hq,hh,hrecord,hw⟩ := Anchor119.snapshot
  change run 2594120 blank = some c at hr
  have offset : ((115 : Int)-(-2114)-99).toNat = 2130 := by decide
  have ht : tail100 c = window ⟨0, by decide⟩ := by
    simpa only [tail100,hh,hrecord,hw,offset] using finish100
  rw [execFast_eq,hr]
  simp only [Option.map_some,anchorSnapshot,hq,hh,hrecord,ht,expectedAnchor]

theorem blank_anchor :
    ∃ c, run 2594120 blank = some c ∧ anchorSnapshot c = expectedAnchor := by
  have h := anchor_check
  rw [execFast_eq] at h
  cases hr : run 2594120 blank with
  | none => simp [hr] at h
  | some c => exact ⟨c, rfl, by simpa [hr] using h⟩

#print axioms blank_anchor

end Holdout696
