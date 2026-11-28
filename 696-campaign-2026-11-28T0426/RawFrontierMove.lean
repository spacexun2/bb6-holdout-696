import RawGroupCount
import DeepRepairPrefix
import LeadingMarker

namespace Holdout696.PairedClocks

open Holdout696.TripTransducer

def holePositions (origin : Nat) : List Bool → List Nat
  | [] => []
  | false :: rest => origin :: holePositions (origin+1) rest
  | true :: rest => holePositions (origin+1) rest

theorem holePositionsAppend (p : Nat) (a b : List Bool) :
    holePositions p (a++b) = holePositions p a ++ holePositions (p+a.length) b := by
  induction a generalizing p with
  | nil => simp [holePositions]
  | cons a rest ih =>
    have same : p+(rest.length+1)=(p+1)+rest.length := by omega
    cases a <;> simp [holePositions,ih,same]

theorem holePositionsInRange {p j : Nat} {word : List Bool} (inside : j ∈ holePositions p word) :
    p ≤ j ∧ j < p+word.length := by
  induction word generalizing p with
  | nil => simp [holePositions] at inside
  | cons v more ih =>
    cases v with
    | false =>
      simp only [holePositions,List.mem_cons] at inside
      rcases inside with rfl|h
      · simp
      · have bound := ih h
        simp only [List.length_cons]
        omega
    | true =>
      have bound := ih inside
      simp only [List.length_cons]
      omega

theorem positionsGiveLabels (p : Nat) (word : List Bool) :
    (holePositions p word).map (·%3) = holeLabels p word := by
  induction word generalizing p with
  | nil => rfl
  | cons v tail ih => cases v <;> simp [holePositions,holeLabels,ih]

def oneGap (previous : Option Nat) (next : Nat) : List Bool :=
  match previous with
  | none => []
  | some p => if p%3=next%3 then [] else [decide (p+1 < next)]

def gapFlags (previous : Option Nat) : List Nat → List Bool
  | [] => []
  | q::qs => oneGap previous q ++ gapFlags (some q) qs

def lastBefore (previous : Option Nat) (positions : List Nat) : Option Nat :=
  positions.foldl (fun _ p => some p) previous

theorem flagsAppend (previous : Option Nat) (a b : List Nat) :
    gapFlags previous (a++b) = gapFlags previous a ++ gapFlags (lastBefore previous a) b := by
  induction a generalizing previous with
  | nil => rfl
  | cons v tail ih =>
    simp [gapFlags,lastBefore,ih,List.append_assoc]

theorem joinedFlags (prefixCells : List Nat) (edge q : Nat) (tail : List Nat) :
    gapFlags none ((prefixCells++[edge]) ++ q :: tail) =
      gapFlags none (prefixCells++[edge]) ++ oneGap (some edge) q ++ gapFlags none (q::tail) := by
  rw [flagsAppend]
  simp [lastBefore,List.foldl_append,gapFlags,oneGap,List.append_assoc]

theorem flagsOfTail (p q : Nat) (parts : List Nat) :
    gapFlags none (p::q::parts) = oneGap (some p) q ++ gapFlags none (q::parts) := by rfl

theorem flagsWithStart (p : Nat) (positions : List Nat) :
    (gapFlags (some p) positions).length = residueRuns (some (p%3)) (positions.map (·%3)) := by
  induction positions generalizing p with
  | nil => rfl
  | cons q tail ih => simp [gapFlags,oneGap,residueRuns,separation,ih]; split <;> simp_all

theorem flagsOfNonempty (p : Nat) (positions : List Nat) :
    (gapFlags none (p::positions)).length+1 = residueRuns none ((p::positions).map (·%3)) := by
  simp [gapFlags,oneGap,residueRuns,separation,flagsWithStart,Nat.add_comm]

private theorem flagCountEq {positions : List Nat} (nonempty : positions ≠ []) :
    (gapFlags none positions).length+1 = residueRuns none (positions.map (·%3)) := by
  cases positions with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps => exact flagsOfNonempty p ps

private theorem nonemptySnoc {positions : List Nat} (h : positions ≠ []) :
    ∃ stem p, positions = stem++[p] := by
  induction positions with
  | nil => exact False.elim (h rfl)
  | cons p rest ih =>
    by_cases done : rest = []
    · exact ⟨[],p,by simp [done]⟩
    · obtain ⟨stem,q,desc⟩ := ih done
      exact ⟨p::stem,q,by rw [desc]; rfl⟩

theorem ordinaryEnds (atoms : List Atom) (extra : Nat) :
    ∃ inStem outStem, inTape (atoms++[.ordinary extra]) = inStem++[false] ∧
      paint (atoms++[.ordinary extra]) = outStem++[true] := by
  obtain ⟨outBase, painted, _⟩ := paint_split atoms [.ordinary extra]
  have finish : ∃ written, paint [.ordinary extra] = written++[true] := by
    cases extra with
    | zero => exact ⟨[true,true],rfl⟩
    | succ extra => exact ⟨List.replicate extra true++[false,true,true],by
      simp [paint,nextState,retBit,output,List.append_assoc]⟩
  obtain ⟨endWord, endOfPaint⟩ := finish
  rw [inTapeAppend,inTapeSingle,painted]
  refine ⟨inTape atoms++(true::true::List.replicate extra true),outBase++endWord,?_,?_⟩
  · simp [input,List.append_assoc]
  · rw [endOfPaint,List.append_assoc]

private theorem joinOpens (beforeLeft afterLeft suffix : List Nat) (d retreat next : Nat)
    (positive : 0 < d) (clearance : retreat+1 < next)
    (fewerLeft : (gapFlags none (afterLeft++[retreat])).length ≤
      (gapFlags none (beforeLeft++[d-1])).length)
    (equalTotal :
      (gapFlags none ((beforeLeft++[d-1]) ++ d :: next :: suffix)).length =
      (gapFlags none ((afterLeft++[retreat]) ++ next :: suffix)).length) :
    FrontierMove (gapFlags none ((beforeLeft++[d-1]) ++ d :: next :: suffix))
      (gapFlags none ((afterLeft++[retreat]) ++ next :: suffix)) := by
  have different : (d-1)%3 ≠ d%3 := by omega
  have oldJoin : oneGap (some (d-1)) d = [false] := by
    have adj : ¬ (d-1)+1<d := by omega
    simp [oneGap,different,adj]
  rw [joinedFlags,oldJoin,joinedFlags,flagsOfTail d next suffix] at equalTotal
  simp only [List.length_append,List.length_singleton] at equalTotal
  have keepJoin : retreat%3 ≠ next%3 := by
    intro same
    simp [oneGap,same] at equalTotal
    omega
  have keepRight : d%3 = next%3 := by
    by_cases same : d%3 = next%3
    · exact same
    · simp [oneGap,same,keepJoin,clearance] at equalTotal
      omega
  have newJoin : oneGap (some retreat) next = [true] := by
    simp [oneGap,keepJoin,clearance]
  have right : oneGap (some d) next = [] := by simp [oneGap,keepRight]
  rw [joinedFlags,oldJoin,joinedFlags,newJoin,flagsOfTail d next suffix,right,List.nil_append]
  rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append]
  apply FrontierMove.opens
  simp [newJoin,right] at equalTotal
  omega

private def oldHoles (p : Nat) (parts : List (Nat×Nat)) (terminal : Nat) (tail : List Bool) : List Nat :=
  holePositions p (inTape (groupedAtoms parts terminal) ++ false :: tail)

private def newHoles (p : Nat) (parts : List (Nat×Nat)) (terminal : Nat) (tail : List Bool) : List Nat :=
  holePositions p (paint (groupedAtoms parts terminal) ++ true :: tail)

private theorem existingZeroProducesPosition (p : Nat) (word : List Bool) (zero : false∈word) :
    holePositions p word ≠ [] := by
  induction word generalizing p with
  | nil => simp at zero
  | cons b more ih =>
    cases b with
    | false => simp [holePositions]
    | true => exact ih (p+1) (by simpa using zero)

theorem rawPaintMakesMove (p : Nat) (part : Nat×Nat) (parts : List (Nat×Nat)) (terminal : Nat)
    (tail : List Bool) (sentinel : false ∈ tail) :
    FrontierMove (gapFlags none (oldHoles p (part::parts) terminal tail))
      (gapFlags none (newHoles p (part::parts) terminal tail)) := by
  let atoms := groupedAtoms (part::parts) terminal
  let d := p+(inTape atoms).length
  let ending := holePositions (d+1) tail
  have endingNonempty : ending ≠ [] := by
    exact existingZeroProducesPosition (d+1) tail sentinel
  have oldDecomp : oldHoles p (part::parts) terminal tail =
      holePositions p (inTape atoms) ++ d :: ending := by
    simp [oldHoles,atoms,d,ending,holePositionsAppend,holePositions]
  have newDecomp : newHoles p (part::parts) terminal tail =
      holePositions p (paint atoms) ++ ending := by
    simp [newHoles,atoms,d,ending,holePositionsAppend,holePositions,paintLength]
  have oldNonempty : oldHoles p (part::parts) terminal tail ≠ [] := by simp [oldDecomp]
  have newNonempty : newHoles p (part::parts) terminal tail ≠ [] := by
    simp [newDecomp,endingNonempty]
  let before := oldHoles p (part::parts) terminal tail
  let after := newHoles p (part::parts) terminal tail
  have beforeCount := flagCountEq oldNonempty
  have afterCount := flagCountEq newNonempty
  change (gapFlags none before).length+1 = _ at beforeCount
  change (gapFlags none after).length+1 = _ at afterCount
  rw [oldHoles,positionsGiveLabels] at beforeCount
  rw [newHoles,positionsGiveLabels] at afterCount
  change (gapFlags none before).length+1 = residueRuns none (oldLabels p (part::parts) terminal tail)
    at beforeCount
  change (gapFlags none after).length+1 = residueRuns none (newLabels p (part::parts) terminal tail)
    at afterCount
  have total := paintRunsNonincreasing p part parts terminal tail none
  rw [← beforeCount,← afterCount] at total
  by_cases loss : (gapFlags none after).length < (gapFlags none before).length
  · exact .loses loss
  have equal : (gapFlags none before).length = (gapFlags none after).length := by omega
  cases terminal with
  | succ terminal =>
    have smaller := terminalPaintRunsDecrease p part parts terminal tail none
    rw [← beforeCount,← afterCount] at smaller
    omega
  | zero =>
    obtain ⟨stem,last,suffix⟩ := ordinaryAtEnd part parts
    obtain ⟨inStem,outStem,inputEnd,outputEnd⟩ := ordinaryEnds stem last
    have bodyEnd : inTape atoms = inStem++[false] := by simpa [atoms,suffix] using inputEnd
    have destEnd : paint atoms = outStem++[true] := by simpa [atoms,suffix] using outputEnd
    have positive : 0 < d := by simp [d,bodyEnd]; omega
    have leftOld : holePositions p (inTape atoms) = holePositions p inStem ++ [d-1] := by
      rw [bodyEnd,holePositionsAppend]
      have lastPlace : p+inStem.length = d-1 := by simp [d,bodyEnd]
      simp [holePositions,lastPlace]
    cases tailPlaces : ending with
    | nil => exact False.elim (endingNonempty tailPlaces)
    | cons next more =>
      let newLeft := holePositions p (paint atoms)
      have oldFlags : gapFlags none before =
          gapFlags none (holePositions p inStem ++ [d-1]) ++ [false] ++
          gapFlags none (d::next::more) := by
        change gapFlags none (oldHoles p (part::parts) 0 tail) = _
        rw [oldDecomp,leftOld,tailPlaces,joinedFlags]
        have different : (d-1)%3 ≠ d%3 := by omega
        have adj : ¬ (d-1)+1<d := by omega
        simp [oneGap,different,adj]
      have rightBound : (gapFlags none (next::more)).length ≤
          (gapFlags none (d::next::more)).length := by
        simp [flagsOfTail]
      have hasLeft : newLeft ≠ [] := by
        intro empty
        have newFlags : gapFlags none after = gapFlags none (next::more) := by
          change gapFlags none (newHoles p (part::parts) 0 tail) = _
          rw [newDecomp,tailPlaces]
          change gapFlags none (newLeft ++ next::more) = _
          rw [empty,List.nil_append]
        rw [oldFlags,newFlags,List.length_append,List.length_append,List.length_singleton] at equal
        omega
      obtain ⟨leftPart,retreat,leftShape⟩ := nonemptySnoc hasLeft
      have oldLeftNonempty : holePositions p (inTape atoms) ≠ [] := by simp [leftOld]
      have leftCount := orderedCopiesReduceRuns (corePaintCopies p (part::parts)) none
      change residueRuns none (holeLabels p (paint atoms)) ≤
          residueRuns none (holeLabels p (inTape atoms)) at leftCount
      rw [← positionsGiveLabels,← positionsGiveLabels,← flagCountEq hasLeft,
        ← flagCountEq oldLeftNonempty,leftOld] at leftCount
      have shorter : (gapFlags none (leftPart++[retreat])).length ≤
          (gapFlags none (holePositions p inStem ++ [d-1])).length := by
        change (gapFlags none newLeft).length+1 ≤ _ at leftCount
        rw [leftShape] at leftCount
        omega
      have retreatIn : retreat ∈ holePositions p outStem := by
        have full : retreat ∈ newLeft := by simp [leftShape]
        simpa [newLeft,destEnd,holePositionsAppend,holePositions] using full
      have boundLeft := (holePositionsInRange retreatIn).2
      have paintSize : p+outStem.length+1 = d := by
        have ds := paintLength atoms
        rw [destEnd,List.length_append,List.length_singleton] at ds
        unfold d
        omega
      have nextIn : next ∈ holePositions (d+1) tail := by
        change next ∈ ending
        simp [tailPlaces]
      have boundRight := (holePositionsInRange nextIn).1
      have fit : retreat+1 < next := by omega
      change FrontierMove (gapFlags none before) (gapFlags none after)
      have beforeShape : before = (holePositions p inStem ++ [d-1]) ++ d::next::more := by
        change oldHoles p (part::parts) 0 tail = _
        rw [oldDecomp,leftOld,tailPlaces]
      have afterShape : after = (leftPart++[retreat]) ++ next::more := by
        change newHoles p (part::parts) 0 tail = _
        rw [newDecomp,tailPlaces]
        change newLeft ++ next::more = _
        rw [leftShape]
      rw [beforeShape,afterShape] at equal ⊢
      exact joinOpens _ _ _ d retreat next positive fit shorter equal

theorem normalizedPaintMakesMove (p extra : Nat) (rest : List Atom) (tail : List Bool)
    (sentinel : false ∈ tail) :
    FrontierMove (gapFlags none (holePositions p (inTape (.ordinary extra::rest) ++ false::tail)))
      (gapFlags none (holePositions p (paint (.ordinary extra::rest) ++ true::tail))) := by
  obtain ⟨parts,terminal,h⟩ := atomsHaveSegments rest
  have eq : groupedAtoms ((0,extra)::parts) terminal = .ordinary extra::rest := by
    rw [groupedAtomsCons,h]
    rfl
  simpa [oldHoles,newHoles,eq] using rawPaintMakesMove p (0,extra) parts terminal tail sentinel

private theorem shiftHolePositions (p offset : Nat) (word : List Bool) :
    holePositions (p+offset) word = (holePositions p word).map (·+offset) := by
  induction word generalizing p with
  | nil => rfl
  | cons v rest ih =>
    have h : p+offset+1=p+1+offset := by omega
    cases v <;> simp [holePositions,h,ih]

private theorem shiftOneGap (p : Option Nat) (q n : Nat) :
    oneGap (p.map (·+n)) (q+n) = oneGap p q := by
  cases p with
  | none => rfl
  | some p =>
    have lane : (p+n)%3 = (q+n)%3 ↔ p%3=q%3 := by omega
    have dist : p+n+1 < q+n ↔ p+1<q := by omega
    simp [oneGap,lane,dist]

private theorem shiftGapFlags (p : Option Nat) (positions : List Nat) (n : Nat) :
    gapFlags (p.map (·+n)) (positions.map (·+n)) = gapFlags p positions := by
  induction positions generalizing p with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons,gapFlags,shiftOneGap]
    exact congrArg ((oneGap p q) ++ ·) (ih (some q))

def wordFlags (word : List Bool) : List Bool := gapFlags none (holePositions 0 word)

theorem wordFlagsLeadingOnes (n : Nat) (word : List Bool) :
    wordFlags (List.replicate n true ++ word) = wordFlags word := by
  have noPositions : holePositions 0 (List.replicate n true) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ,holePositions]
      change holePositions (0+1) (List.replicate n true) = []
      rw [shiftHolePositions,ih,List.map_nil]
  unfold wordFlags
  rw [holePositionsAppend,noPositions,List.nil_append,List.length_replicate,shiftHolePositions]
  exact shiftGapFlags none _ _

/-- The finite word strictly to the right of a fresh marker, through a
    fixed zero sentinel to the right of the delimiter. The output includes
    one or two new leading ones from the exact raw normalization. -/
inductive ConfinedReturn : List Bool → List Bool → Prop
  | complete (extra : Nat) (rest : List Atom) (tail : List Bool) :
      false ∈ tail →
      ConfinedReturn (inTape (.ordinary extra::rest) ++ false :: tail)
        (leadingOnes extra ++ (paint (.ordinary extra::rest) ++ true :: tail))

theorem confinedReturnIsRaw {a b : List Bool} (edge : ConfinedReturn a b) (head record : Int) :
    ∃ cost nextHead nextRecord,
      0 < cost ∧ Holdout696.run cost (atHead .a head record [] (false::a)) =
        some (atHead .a nextHead nextRecord [] (false::b)) := by
  cases edge with
  | complete extra rest tail later =>
    refine ⟨tripCost (.ordinary extra::rest) + extraCost extra,nextHead extra head,
      max record (head+1+(inTape (.ordinary extra::rest)).length),?_,?_⟩
    · unfold tripCost
      omega
    · exact normalizeLeading extra rest tail head record

theorem confinedReturnDropsRank {a b : List Bool} (edge : ConfinedReturn a b) :
    FrontierMove (wordFlags a) (wordFlags b) := by
  cases edge with
  | complete extra rest tail sentinel =>
    cases extra with
    | zero =>
      change FrontierMove (wordFlags _) (wordFlags (List.replicate 1 true ++ _))
      rw [wordFlagsLeadingOnes]
      exact normalizedPaintMakesMove 0 0 rest tail sentinel
    | succ extra =>
      change FrontierMove (wordFlags _) (wordFlags (List.replicate 2 true ++ _))
      rw [wordFlagsLeadingOnes]
      exact normalizedPaintMakesMove 0 (extra+1) rest tail sentinel

theorem cannotStayBelowSentinelForever (word : Nat → List Bool)
    (every : ∀ n, ConfinedReturn (word n) (word (n+1))) : False := by
  have follows : ∀ n, FrontierWalk n (wordFlags (word 0)) (wordFlags (word n)) := by
    intro n
    induction n with
    | zero => exact .empty _
    | succ n ih => exact .step ih (confinedReturnDropsRank (every n))
  let cap := 2^((wordFlags (word 0)).length+1)-2
  have outside : cap+1 ≤ cap := frontierWalkBudget (follows (cap+1))
  omega

#print axioms rawPaintMakesMove
#print axioms confinedReturnIsRaw
#print axioms confinedReturnDropsRank
#print axioms cannotStayBelowSentinelForever

end Holdout696.PairedClocks
