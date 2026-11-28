import LeadingMarker

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.TripTransducer

def caCell (a b : Bool) : Bool := !(xor a b)

def virtualTail : List Bool := [true,true,false]

def stencilWith (body future : List Bool) : List Bool :=
  List.zipWith caCell body ((body ++ future).drop 3)

def stencil3 (body : List Bool) : List Bool := stencilWith body virtualTail

private theorem zipOnes (n : Nat) :
    List.zipWith caCell (List.replicate n true) (List.replicate n true) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n _ => simp [List.replicate_succ,caCell]

private theorem inputLength (extra : Nat) : (input (.ordinary extra)).length = extra+3 := by
  simp [input]

private theorem firstThreeOrdinary (xs : List Nat) (later : List Atom) :
    let future := [true,true, !(retBit (nextState later))]
    ((inTape (xs.map Atom.ordinary) ++ future).take 3) =
      [true,true, !(retBit (nextState (xs.map Atom.ordinary ++ later)))] := by
  dsimp only
  cases xs with
  | nil => rfl
  | cons extra xs =>
    cases extra <;> simp [inTape,input,nextState,retBit,retState,List.replicate_succ]

private theorem localStencil (extra : Nat) (q : State) :
    List.zipWith caCell (input (.ordinary extra))
       ((input (.ordinary extra)).drop 3 ++ [true,true,!(retBit q)]) = output q (.ordinary extra) := by
  cases extra with
  | zero => cases q <;> rfl
  | succ n =>
    have hdrop : (input (.ordinary (n+1))).drop 3 = List.replicate n true ++ [false] := by
      simp [input,List.replicate_succ]
    have hi : input (.ordinary (n+1)) = List.replicate n true ++ [true,true,true,false] := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp [input,List.replicate_succ] at ih ⊢
        simpa [List.replicate_succ] using congrArg (true :: ·) ih
    rw [hdrop,hi,List.append_assoc,List.zipWith_append (by rfl),zipOnes]
    cases q <;> rfl

theorem painting_ordinary_prefix (xs : List Nat) (later : List Atom) :
    let future := [true,true, !(retBit (nextState later))]
    paint (xs.map Atom.ordinary ++ later) = stencilWith (inTape (xs.map Atom.ordinary)) future ++ paint later := by
  dsimp only
  let future := [true,true, !(retBit (nextState later))]
  induction xs with
  | nil => rfl
  | cons extra xs ih =>
    let atom := input (.ordinary extra)
    let body := inTape (xs.map Atom.ordinary)
    have length : 3 ≤ atom.length := by simp [atom,inputLength]
    have segment : ((atom++body)++future).drop 3 =
        (atom.drop 3 ++ (body++future).take 3) ++ (body++future).drop 3 := by
      rw [List.append_assoc,List.drop_append_of_le_length length,List.append_assoc,List.take_append_drop]
    have lengthPair : atom.length = (atom.drop 3 ++ (body++future).take 3).length := by
      simp [List.length_append,List.length_drop,List.length_take,future]
      omega
    change output (nextState (xs.map Atom.ordinary ++ later)) (.ordinary extra) ++
        paint (xs.map Atom.ordinary ++ later) = stencilWith (atom++body) future ++ paint later
    unfold stencilWith
    rw [segment,List.zipWith_append lengthPair]
    have h := firstThreeOrdinary xs later
    change (body++future).take 3 = _ at h
    rw [h,localStencil,ih,List.append_assoc]
    rfl

theorem painting_ordinary_eq_stencil (xs : List Nat) :
    paint (xs.map Atom.ordinary) = stencil3 (inTape (xs.map Atom.ordinary)) := by
  simpa [stencil3,virtualTail,nextState,retBit,paint] using painting_ordinary_prefix xs []

theorem stencil_inside {body future : List Bool} {j : Nat} (h : j+3 < body.length) :
    (stencilWith body future)[j]? = some (caCell (body[j]'(by omega)) (body[j+3]'h)) := by
  have eq : 3+j=j+3 := by omega
  rw [stencilWith,List.getElem?_zipWith,List.getElem?_drop,eq,List.getElem?_append_left h,
    List.getElem?_eq_getElem h,List.getElem?_eq_getElem (by omega : j < body.length)]

theorem painted_prefix_inside (xs : List Nat) (later : List Atom) {j : Nat}
    (h : j+3 < (inTape (xs.map Atom.ordinary)).length) :
    let body := inTape (xs.map Atom.ordinary)
    (paint (xs.map Atom.ordinary ++ later))[j]? =
      some (caCell (body[j]'(by change j < (inTape (xs.map Atom.ordinary)).length; omega)) (body[j+3]'h)) := by
  dsimp only
  rw [painting_ordinary_prefix]
  have size :
      (stencilWith (inTape (xs.map Atom.ordinary)) [true,true, !retBit (nextState later)]).length =
        (inTape (xs.map Atom.ordinary)).length := by simp [stencilWith,List.length_zipWith]
  rw [List.getElem?_append_left (by rw [size]; omega)]
  exact stencil_inside h

/-- The exact ordinary raw trip, with the independent three-cell stencil as
    its painted portion. The head and the marker still follow the atom law. -/
theorem ordinary_raw_stencil (xs : List Nat) (l w : List Bool) (h r : Int) :
    let atoms := xs.map Atom.ordinary
    let body := inTape atoms
    run (tripCost atoms) (atHead .a h r l (false :: (body ++ false :: w))) =
    some (leftInput .a (h-1) (max r (h+1+body.length)) l
      (retBit (nextState atoms) :: (stencil3 body ++ true :: w))) := by
  dsimp only
  rw [run_trip,pop_view,painting_ordinary_eq_stencil]

theorem ordinary_normalized_stencil (extra : Nat) (xs : List Nat) (w : List Bool) (h r : Int) :
    let atoms := (extra::xs).map Atom.ordinary
    let body := inTape atoms
    run (tripCost atoms + extraCost extra) (atHead .a h r [] (false :: (body ++ false :: w))) =
    some (atHead .a (nextHead extra h) (max r (h+1+body.length)) []
      (false :: (leadingOnes extra ++ (stencil3 body ++ true :: w)))) := by
  dsimp only
  rw [← painting_ordinary_eq_stencil]
  exact normalizeLeading extra (xs.map Atom.ordinary) w h r

#print axioms painting_ordinary_eq_stencil
#print axioms painting_ordinary_prefix
#print axioms painted_prefix_inside
#print axioms ordinary_raw_stencil
#print axioms ordinary_normalized_stencil

end Holdout696.PairedClocks
