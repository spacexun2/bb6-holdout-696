import GroupOrder

namespace Holdout696.PairedClocks

open Holdout696.TripTransducer

/-- Residues of the zero cells through a supplied finite right endpoint. -/
def holeLabels (atCell : Nat) : List Bool → List Nat
  | [] => []
  | false :: rest => (atCell%3) :: holeLabels (atCell+1) rest
  | true :: rest => holeLabels (atCell+1) rest

theorem holeLabelsAppend (p : Nat) (a b : List Bool) :
    holeLabels p (a++b) = holeLabels p a ++ holeLabels (p+a.length) b := by
  induction a generalizing p with
  | nil => simp [holeLabels]
  | cons v vs ih =>
    have same : p + (vs.length+1) = (p+1)+vs.length := by omega
    cases v <;> simp [holeLabels,ih,same]

theorem holeLabelsOnes (p n : Nat) (w : List Bool) :
    holeLabels p (List.replicate n true ++ w) = holeLabels (p+n) w := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have same : p+(n+1) = (p+1)+n := by omega
    simp [List.replicate_succ,holeLabels,ih,same]

theorem holeLabelsLaneShift (p k : Nat) (w : List Bool) :
    holeLabels (p+3*k) w = holeLabels p w := by
  induction w generalizing p with
  | nil => rfl
  | cons v rest ih =>
    have shift : p+3*k+1=p+1+3*k := by omega
    have residue : (p+3*k)%3=p%3 := by omega
    cases v <;> simp [holeLabels,shift,residue,ih]

def tokenAtoms (m : Nat) : List Atom := List.replicate m .token

def segmentAtoms (part : Nat × Nat) : List Atom :=
  tokenAtoms part.1 ++ [.ordinary part.2]

def groupedAtoms (parts : List (Nat × Nat)) (terminal : Nat) : List Atom :=
  parts.flatMap segmentAtoms ++ tokenAtoms terminal

theorem atomsHaveSegments (atoms : List Atom) :
    ∃ parts terminal, atoms = groupedAtoms parts terminal := by
  induction atoms with
  | nil => exact ⟨[],0,rfl⟩
  | cons a rest ih =>
    obtain ⟨parts,terminal,h⟩ := ih
    cases a with
    | ordinary n =>
      exact ⟨(0,n)::parts,terminal,by
        simp [h,groupedAtoms,segmentAtoms,tokenAtoms]⟩
    | token =>
      cases parts with
      | nil =>
        exact ⟨[],terminal+1,by simp [h,groupedAtoms,tokenAtoms,List.replicate_succ]⟩
      | cons branch parts =>
        exact ⟨(branch.1+1,branch.2)::parts,terminal,by
          simp [h,groupedAtoms,segmentAtoms,tokenAtoms,List.replicate_succ]⟩

theorem groupedAtomsCons (part : Nat × Nat) (parts : List (Nat × Nat)) (terminal : Nat) :
    groupedAtoms (part::parts) terminal = segmentAtoms part ++ groupedAtoms parts terminal := by
  simp [groupedAtoms,List.append_assoc]

theorem inTapeAppend (a b : List Atom) : inTape (a++b) = inTape a ++ inTape b := by
  simp [inTape,List.flatMap_append]

theorem inTapeSingle (a : Atom) : inTape [a] = input a := by simp [inTape]

theorem tokenInputLen (m : Nat) : (inTape (tokenAtoms m)).length = 3*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ([true,false,true] ++ inTape (tokenAtoms m)).length = 3*(m+1)
    simp only [List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem ordinaryInputLen (n : Nat) : (input (.ordinary n)).length = n+3 := by
  simp [input]

def segmentWidth (part : Nat × Nat) : Nat := 3*part.1+part.2+3
def lastLabel (p : Nat) (part : Nat × Nat) : Nat := (p+segmentWidth part-1)%3

theorem segmentInputLen (part : Nat × Nat) :
    (inTape (segmentAtoms part)).length = segmentWidth part := by
  rw [segmentAtoms,inTapeAppend,inTapeSingle,List.length_append,tokenInputLen,ordinaryInputLen]
  unfold segmentWidth
  omega

theorem tokenInputLabels (p m : Nat) :
    holeLabels p (inTape (tokenAtoms m)) = List.replicate m ((p+1)%3) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    change (p+1)%3 :: holeLabels (p+1+1+1) (inTape (tokenAtoms m)) = _
    have residue : (p+1+1+1+1)%3 = (p+1)%3 := by omega
    simp [ih,residue,List.replicate_succ]

theorem ordinaryInputLabels (p n : Nat) :
    holeLabels p (input (.ordinary n)) = [(p+n+2)%3] := by
  have position : p+1+1+n=p+n+2 := by omega
  simp [input,holeLabels,holeLabelsOnes,position]

theorem segmentInputLabels (p : Nat) (part : Nat × Nat) :
    holeLabels p (inTape (segmentAtoms part)) =
      List.replicate part.1 ((p+1)%3) ++ [lastLabel p part] := by
  rw [segmentAtoms,inTapeAppend,holeLabelsAppend,tokenInputLen,tokenInputLabels,inTapeSingle]
  rw [ordinaryInputLabels]
  have equal : p+3*part.1+part.2+2 = p+segmentWidth part-1 := by
    unfold segmentWidth
    omega
  rw [equal,lastLabel]

def segmentPaint (part : Nat × Nat) (later : List Atom) : List Bool :=
  match part.1 with
  | 0 => output (nextState later) (.ordinary part.2)
  | m+1 => List.replicate (3*m) true ++
      [true,true,!retBit (retState (.ordinary part.2))] ++
      output (nextState later) (.ordinary part.2)

theorem segmentPaintEq (part : Nat × Nat) (later : List Atom) :
    paint (segmentAtoms part ++ later) = segmentPaint part later ++ paint later := by
  rcases part with ⟨m,n⟩
  cases m with
  | zero => rfl
  | succ m =>
    simp only [segmentAtoms,List.append_assoc,List.singleton_append,tokenAtoms]
    rw [packedTokensPaint]
    simp [segmentPaint,paint,nextState,List.append_assoc]

theorem segmentPaintLen (part : Nat × Nat) (later : List Atom) :
    (segmentPaint part later).length = segmentWidth part := by
  have h := paintLength (segmentAtoms part ++ later)
  rw [segmentPaintEq,inTapeAppend,List.length_append,List.length_append,
    segmentInputLen,paintLength] at h
  omega

theorem ordinaryOutputLabels (p n : Nat) (q : Holdout696.State) :
    ∃ copies, holeLabels p (output q (.ordinary n)) = List.replicate copies ((p+n+2)%3) := by
  cases n with
  | zero =>
    have index : p+1+1 = p+2 := by omega
    cases ready : retBit q with
    | false => exact ⟨1,by simp [output,ready,holeLabels,index]⟩
    | true => exact ⟨0,by simp [output,ready,holeLabels]⟩
  | succ n =>
    have front : (p+n)%3 = (p+(n+1)+2)%3 := by omega
    have rear : (p+n+1+1+1)%3 = (p+(n+1)+2)%3 := by omega
    cases ready : retBit q with
    | false => exact ⟨2,by simp [output,ready,holeLabelsOnes,holeLabels,front,rear]⟩
    | true => exact ⟨1,by simp [output,ready,holeLabelsOnes,holeLabels,front]⟩

theorem segmentPaintLabels (p : Nat) (part : Nat × Nat) (later : List Atom) :
    ∃ copies, holeLabels p (segmentPaint part later) =
      List.replicate copies (lastLabel p part) := by
  rcases part with ⟨m,n⟩
  cases m with
  | zero =>
    obtain ⟨copies,h⟩ := ordinaryOutputLabels p n (nextState later)
    have eq : p+n+2 = p+segmentWidth (0,n)-1 := by simp [segmentWidth]; omega
    exact ⟨copies,by
      change _ = List.replicate copies ((p+segmentWidth (0,n)-1)%3)
      rw [← eq]
      exact h⟩
  | succ m =>
    let start := p+3*m+1+1+1
    obtain ⟨copies,h⟩ := ordinaryOutputLabels start n (nextState later)
    have eq : start+n+2 = p+segmentWidth (m+1,n)-1 := by
      simp [start,segmentWidth]
      omega
    rw [eq,← lastLabel] at h
    cases n with
    | zero =>
      have label : (p+3*m+1+1)%3 = lastLabel p (m+1,0) := by
        unfold lastLabel segmentWidth
        omega
      refine ⟨copies+1,?_⟩
      simp [segmentPaint,holeLabelsOnes,holeLabels,retState,retBit,start,← h,label,List.replicate_succ]
    | succ n =>
      refine ⟨copies,?_⟩
      have filled : (!retBit .e) = true := rfl
      have view : holeLabels p (segmentPaint (m+1,n+1) later) =
          holeLabels start (output (nextState later) (.ordinary (n+1))) := by
        simp [segmentPaint,holeLabelsOnes,holeLabels,retState,filled,start]
      rw [view,h]

theorem finalTokensPaintLabels (p m : Nat) (suffix : List Bool) :
    holeLabels p (paint (tokenAtoms m) ++ true :: suffix) =
      List.replicate (if m=0 then 0 else 1) ((p+2)%3) ++ holeLabels (p+1) suffix := by
  rw [holeLabelsAppend,paintLength,tokenInputLen]
  have shifted : p+3*m+1 = p+1+3*m := by omega
  simp only [holeLabels,shifted,holeLabelsLaneShift,List.append_cancel_right_eq]
  cases m with
  | zero => rfl
  | succ m =>
    have whole : paint (tokenAtoms (m+1)) = List.replicate (3*m) true ++ [true,true,false] := by
      have h := packedTokensPaint m []
      simpa [tokenAtoms,nextState,retBit,paint] using h
    have label : (p+3*m+1+1)%3=(p+2)%3 := by omega
    simp [whole,holeLabelsOnes,holeLabels,label]

def oldLabels (p : Nat) (parts : List (Nat×Nat)) (terminal : Nat) (tail : List Bool) : List Nat :=
  holeLabels p (inTape (groupedAtoms parts terminal) ++ false :: tail)

def newLabels (p : Nat) (parts : List (Nat×Nat)) (terminal : Nat) (tail : List Bool) : List Nat :=
  holeLabels p (paint (groupedAtoms parts terminal) ++ true :: tail)

theorem oldLabelsCons (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) :
    oldLabels p (part::parts) terminal tail =
      (List.replicate part.1 ((p+1)%3) ++ [lastLabel p part]) ++
        oldLabels (p+segmentWidth part) parts terminal tail := by
  unfold oldLabels
  rw [groupedAtomsCons,inTapeAppend,List.append_assoc,holeLabelsAppend,
      segmentInputLabels,segmentInputLen]

theorem newLabelsCons (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) :
    ∃ copies, newLabels p (part::parts) terminal tail =
      List.replicate copies (lastLabel p part) ++ newLabels (p+segmentWidth part) parts terminal tail := by
  obtain ⟨copies,h⟩ := segmentPaintLabels p part (groupedAtoms parts terminal)
  refine ⟨copies,?_⟩
  unfold newLabels
  rw [groupedAtomsCons,segmentPaintEq,List.append_assoc,holeLabelsAppend,
      h,segmentPaintLen]

theorem oldLabelsNil (p terminal : Nat) (tail : List Bool) :
    oldLabels p [] terminal tail = List.replicate terminal ((p+1)%3) ++
      (p%3) :: holeLabels (p+1) tail := by
  have joined : groupedAtoms [] terminal = tokenAtoms terminal := rfl
  have h1 : (p+3*terminal)%3=p%3 := by omega
  have h2 : p+3*terminal+1=p+1+3*terminal := by omega
  simp [oldLabels,joined,holeLabelsAppend,tokenInputLen,tokenInputLabels,holeLabels,h1,h2,
    holeLabelsLaneShift]

theorem newLabelsNil (p terminal : Nat) (tail : List Bool) :
    newLabels p [] terminal tail =
      List.replicate (if terminal=0 then 0 else 1) ((p+2)%3) ++ holeLabels (p+1) tail := by
  exact finalTokensPaintLabels p terminal tail

private theorem emit (label copies : Nat) (stem inputRest outputRest : List Nat)
    (rest : OrderedCopies inputRest outputRest) :
    OrderedCopies (stem ++ label :: inputRest) (List.replicate copies label ++ outputRest) := by
  induction stem with
  | nil =>
    cases copies with
    | zero => exact .erase rest
    | succ n => exact .keep n rest
  | cons a stem ih => exact .erase ih

private theorem identityCopies (labels : List Nat) : OrderedCopies labels labels := by
  induction labels with
  | nil => exact .empty
  | cons label labels ih => exact .keep 0 ih

private theorem replicateJoin (label a b : Nat) :
    List.replicate (a+b) label = List.replicate a label ++ List.replicate b label := by
  induction a with
  | zero => simp
  | succ a ih =>
    have width : a+1+b = a+b+1 := by omega
    rw [width,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem corePaintCopies (p : Nat) (parts : List (Nat×Nat)) :
    OrderedCopies (holeLabels p (inTape (groupedAtoms parts 0)))
      (holeLabels p (paint (groupedAtoms parts 0))) := by
  induction parts generalizing p with
  | nil => exact .empty
  | cons part parts ih =>
    obtain ⟨copies,h⟩ := segmentPaintLabels p part (groupedAtoms parts 0)
    rw [groupedAtomsCons,inTapeAppend,segmentPaintEq,holeLabelsAppend,holeLabelsAppend,
      segmentInputLabels,segmentInputLen,h,segmentPaintLen,List.append_assoc,List.singleton_append]
    exact emit _ copies _ _ _ (ih _)

/-- For a nonempty list of completed segments with no terminal token
    cluster, the last atom is an ordinary one. -/
theorem ordinaryAtEnd (part : Nat×Nat) (parts : List (Nat×Nat)) :
    ∃ stem extra, groupedAtoms (part::parts) 0 = stem ++ [.ordinary extra] := by
  induction parts generalizing part with
  | nil =>
    exact ⟨tokenAtoms part.1,part.2, by
      simp [groupedAtoms,tokenAtoms,segmentAtoms]⟩
  | cons next parts ih =>
    obtain ⟨stem,extra,h⟩ := ih next
    exact ⟨segmentAtoms part ++ stem,extra,by rw [groupedAtomsCons,h,List.append_assoc]⟩

/-- Output labels are an ordered copy image of the input after the final
    token cluster, if any, has had all its labels removed. The position
    of the suffix changes by a multiple of three in this source image. -/
theorem paintOrderedCopies (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) :
    OrderedCopies (oldLabels p (part::parts) 0 tail) (newLabels p (part::parts) terminal tail) := by
  induction parts generalizing p part with
  | nil =>
    obtain ⟨copies,h⟩ := newLabelsCons p part [] terminal tail
    rw [oldLabelsCons,h,oldLabelsNil,newLabelsNil]
    have label : ((p+segmentWidth part)+2)%3 = lastLabel p part := by
      unfold lastLabel segmentWidth
      omega
    rw [label]
    simp only [List.append_assoc,List.singleton_append,List.replicate_zero,List.nil_append]
    rw [← List.append_assoc (List.replicate copies _),← replicateJoin]
    apply emit
    exact .erase (identityCopies _)
  | cons next parts ih =>
    obtain ⟨copies,h⟩ := newLabelsCons p part (next::parts) terminal tail
    rw [oldLabelsCons,h]
    simp only [List.append_assoc,List.singleton_append]
    exact emit _ copies _ _ _ (ih _ _)

private theorem appendStrict (stem a b : List Nat)
    (strict : ∀ previous, residueRuns previous a < residueRuns previous b) :
    ∀ previous, residueRuns previous (stem++a) < residueRuns previous (stem++b) := by
  induction stem with
  | nil => exact strict
  | cons p more ih =>
    intro prev
    simp only [List.cons_append,residueRuns]
    exact Nat.add_lt_add_left (ih (some p)) _

theorem terminalErasureStrict (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) :
    ∀ previous, residueRuns previous (oldLabels p (part::parts) 0 tail) <
      residueRuns previous (oldLabels p (part::parts) (terminal+1) tail) := by
  induction parts generalizing p part with
  | nil =>
    intro previous
    let edge := p+segmentWidth part
    have left : lastLabel p part ≠ (edge+1)%3 := by
      unfold lastLabel edge segmentWidth
      omega
    have right : (edge+1)%3 ≠ edge%3 := by omega
    rw [oldLabelsCons,oldLabelsCons,oldLabelsNil,oldLabelsNil]
    simp only [List.replicate_zero,List.nil_append,List.append_assoc,List.singleton_append]
    exact erasingWholeRunStrict _ _ previous _ _ _ terminal left right
  | cons next parts ih =>
    rw [oldLabelsCons p part (next::parts) 0,oldLabelsCons p part (next::parts) (terminal+1)]
    exact appendStrict _ _ _ (ih _ _)

theorem paintRunsNonincreasing (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) (previous : Option Nat) :
    residueRuns previous (newLabels p (part::parts) terminal tail) ≤
      residueRuns previous (oldLabels p (part::parts) terminal tail) := by
  have owned := orderedCopiesReduceRuns (paintOrderedCopies p part parts terminal tail) previous
  cases terminal with
  | zero => exact owned
  | succ terminal =>
    exact Nat.le_trans owned (Nat.le_of_lt (terminalErasureStrict p part parts terminal tail previous))

theorem terminalPaintRunsDecrease (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat))
    (terminal : Nat) (tail : List Bool) (previous : Option Nat) :
    residueRuns previous (newLabels p (part::parts) (terminal+1) tail) <
      residueRuns previous (oldLabels p (part::parts) (terminal+1) tail) := by
  exact Nat.lt_of_le_of_lt
    (orderedCopiesReduceRuns (paintOrderedCopies p part parts (terminal+1) tail) previous)
    (terminalErasureStrict p part parts terminal tail previous)

/-- The physical crop at the fixed sentinel has the same residue labels
    as the painted body. The fresh marker and possible blip add no holes. -/
theorem normalizedPaintRunsNonincreasing (p extra : Nat) (rest : List Atom) (tail : List Bool) :
    residueRuns none (holeLabels p (paint (.ordinary extra::rest) ++ true :: tail)) ≤
    residueRuns none (holeLabels p (inTape (.ordinary extra::rest) ++ false :: tail)) := by
  obtain ⟨parts,terminal,h⟩ := atomsHaveSegments rest
  have eq : groupedAtoms ((0,extra)::parts) terminal = .ordinary extra::rest := by
    rw [groupedAtomsCons, h]
    rfl
  simpa [newLabels,oldLabels,eq] using paintRunsNonincreasing p (0,extra) parts terminal tail none

#print axioms paintOrderedCopies
#print axioms normalizedPaintRunsNonincreasing
#print axioms terminalPaintRunsDecrease

end Holdout696.PairedClocks
