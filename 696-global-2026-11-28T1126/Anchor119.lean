import AnchorTripData
import AnchorInterface

namespace Holdout696.Anchor119

open Holdout696.TripTransducer
open Holdout696.AnchorTrips

set_option maxRecDepth 40000

private theorem finishLength : finish.cells.length = 2230 := by
  change ((List.range 2230).map _).length = 2230
  simp

theorem snapshot :
    ∃ c, run 2594120 Wide.blankForSeed = some c ∧ c.state = .a ∧
      c.head = -2114 ∧ c.rightRecord = 115 ∧ c.right = finish.cells := by
  have hk := run_respects_key 2594120 Wide.blankForSeed
  change (run 2594120 Wide.blankForSeed).map tapeKey = keyRun 2594120 start.key at hk
  rw [reached] at hk
  cases hr : run 2594120 Wide.blankForSeed with
  | none => simp [hr] at hk
  | some c =>
    have hKey : tapeKey c = finish.key := by simpa [hr] using hk
    have state : c.state = .a := congrArg TapeKey.state hKey
    have head : c.head = -2114 := congrArg TapeKey.head hKey
    have record : c.rightRecord = 115 := congrArg TapeKey.record hKey
    have shape := Wide.shape_on_blank hr
    have size : c.right.length = 2230 := by
      have hlen := shape.2.2 (by omega)
      omega
    refine ⟨c,rfl,state,head,record,?_⟩
    apply List.ext_get
    · exact size.trans finishLength.symm
    · intro j hc hf
      have equality : cellsKey c.right = cellsKey finish.cells :=
        congrArg TapeKey.right hKey
      have hj := reads_eq equality j
      simpa [List.getD,List.getElem?_eq_getElem hc,List.getElem?_eq_getElem hf] using hj

set_option maxHeartbeats 0 in
theorem finish119 : finish.cells.drop 2111 = Wide.word Wide.data 0 := by
  decide +kernel

def readCell (c : Config) (p : Int) : Bool :=
  if p < c.head then c.left.getD (c.head-p-1).toNat false
  else c.right.getD (p-c.head).toNat false

/-- The full blank prefix reaches the precise wide certificate seed. -/
theorem blank119 :
    ∃ c, run 2594120 Wide.blankForSeed = some c ∧ c.state = .a ∧
      c.head = -2114 ∧ c.rightRecord = 115 ∧
      c.right.drop 2111 = Wide.word Wide.data 0 ∧
      (∀ p : Int, 115 < p → readCell c p = false) ∧ Wide.outside Wide.data 0 c := by
  obtain ⟨c,hc,hstate,hhead,hrecord,hcells⟩ := snapshot
  have hword : c.right.drop 2111 = Wide.word Wide.data 0 := hcells ▸ finish119
  have length : c.right.length = 2230 := hcells ▸ finishLength
  refine ⟨c,hc,hstate,hhead,hrecord,hword,?_,?_⟩
  · intro p hp
    have afterHead : ¬ p < c.head := by omega
    have afterTape : c.right.length ≤ (p-c.head).toNat := by omega
    simp [readCell,afterHead,List.getD,List.getElem?_eq_none afterTape]
  · simp [Wide.outside,Wide.windowCut,Wide.suffixAtCut,hhead,hrecord,hword]

theorem noFAtCurrent100FromBlank {n : Nat} {stop : Config}
    (h : run (2594120+n) Wide.blankForSeed = some stop) :
    ¬ (stop.head = stop.rightRecord-99 ∧ stop.state = .f) := by
  obtain ⟨seed, hr, _, _, _, _, _, hs⟩ := blank119
  rw [run_add,hr] at h
  exact Wide.anchored_no_f_at_current100 hs h

theorem haltLeftOfCurrent106FromBlank {n : Nat} {stop : Config}
    (h : run (2594120+n) Wide.blankForSeed = some stop) (halt : step stop = none) :
    stop.head < stop.rightRecord-105 := by
  obtain ⟨seed, hr, _, _, _, _, _, hs⟩ := blank119
  rw [run_add,hr] at h
  exact Wide.anchored_halt_left hs h halt

#print axioms blank119
#print axioms noFAtCurrent100FromBlank
#print axioms haltLeftOfCurrent106FromBlank

end Holdout696.Anchor119
