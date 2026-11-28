import Lean

namespace Holdout696.PairedClocks

/-- Stable-lineage events of a bulk block. A right cut contains the
pass through this block. A left cut contains no such pass. -/
inductive HistoryEvent where
  | full
  | left (predecessorRetreat leadingSpacing : Nat)
  | right (ownRetreat successorSpacing : Nat)

structure WallSpan where
  leftClock : Int
  rightClock : Int
  span : Int

def recordEvent (q : WallSpan) : HistoryEvent → WallSpan
  | .full => ⟨q.leftClock-1,q.rightClock-1,q.span+1⟩
  | .left r s => ⟨q.leftClock+r+s,q.rightClock,q.span-s⟩
  | .right r s => ⟨q.leftClock-1,q.rightClock+r+s,q.span+1-r⟩

structure CutTotals where
  full : Int := 0
  right : Int := 0
  leftNeighbor : Int := 0
  ownLeft : Int := 0
  ownRight : Int := 0
  rightNeighbor : Int := 0

def addEvent (t : CutTotals) : HistoryEvent → CutTotals
  | .full => {t with full := t.full+1}
  | .left r s => {t with leftNeighbor := t.leftNeighbor+r, ownLeft := t.ownLeft+s}
  | .right r s => {t with right := t.right+1, ownRight := t.ownRight+r, rightNeighbor := t.rightNeighbor+s}

def atTotals (birth : WallSpan) (x : CutTotals) : WallSpan :=
  ⟨birth.leftClock+x.leftNeighbor+x.ownLeft-x.right-x.full,
    birth.rightClock+x.ownRight+x.rightNeighbor-x.full,
    birth.span+x.right+x.full-x.ownRight-x.ownLeft⟩

theorem singleEvent (birth : WallSpan) (x : CutTotals) (event : HistoryEvent) :
    recordEvent (atTotals birth x) event = atTotals birth (addEvent x event) := by
  cases event <;> simp only [recordEvent,atTotals,addEvent,WallSpan.mk.injEq] <;>
    exact ⟨by omega,by (first | omega | trivial),by omega⟩

theorem foldedClocks (birth : WallSpan) (path : List HistoryEvent) (x : CutTotals) :
    path.foldl recordEvent (atTotals birth x) = atTotals birth (path.foldl addEvent x) := by
  induction path generalizing x with
  | nil => rfl
  | cons event rest ih => simpa only [List.foldl_cons, singleEvent] using ih (addEvent x event)

theorem dangerousWallBalances (birth : WallSpan) (path : List HistoryEvent)
    (leftWall : (path.foldl recordEvent birth).leftClock = 1)
    (rightWall : (path.foldl recordEvent birth).rightClock = 0) :
    let terminal := path.foldl recordEvent birth
    let x := path.foldl addEvent {}
    x.full = birth.rightClock+x.ownRight+x.rightNeighbor ∧
    terminal.span = birth.span+birth.leftClock-1+x.leftNeighbor-x.ownRight ∧
    terminal.span = birth.span+birth.rightClock+x.right+x.rightNeighbor-x.ownLeft := by
  have anchor : atTotals birth {} = birth := by cases birth <;> simp [atTotals]
  have gained := foldedClocks birth path ({} : CutTotals)
  rw [anchor] at gained
  rw [gained] at leftWall rightWall
  simp only [atTotals] at leftWall rightWall
  rw [gained]
  simp only [atTotals]
  exact ⟨by omega,by omega,by omega⟩

#print axioms foldedClocks
#print axioms dangerousWallBalances

end Holdout696.PairedClocks
