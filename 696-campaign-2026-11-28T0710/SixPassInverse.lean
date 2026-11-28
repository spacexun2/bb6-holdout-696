import CohortCertificate

namespace Holdout696.PairedClocks

/-- Shift the physical frame by four so that the new right endpoint is zero.
The age numbering starts at one, leaving the old theorem's age-zero test idle. -/
def extendedStages : List CohortStage :=
  stages.map (fun s => {s with age := s.age+1, cut := s.cut+4, rightEnd := s.rightEnd+4}) ++
    [⟨32,1031,8,6,32,2,0⟩] ++
    (List.range 6).map (fun j => ⟨33+j,1031,8,0,31+j,0,0⟩)

def extendBackward (s : CohortStage) (after : CohortWord × RetreatHistory) :
    List (CohortWord × RetreatHistory) :=
  (inverseCohort s after.1).filterMap fun (word,retreat) =>
    if word.2 ≤ -4 && (s.age != 1 || (word.1 == 0x1cb && retreat == 0)) then
      some (word, if retreat=0 then after.2 else (s.age-1,retreat)::after.2)
    else none

def extendAll : List CohortStage → (CohortWord × RetreatHistory) →
    List (CohortWord × RetreatHistory)
  | [], atEnd => [atEnd]
  | s::rest, atEnd => (extendAll rest atEnd).flatMap (extendBackward s)

inductive ExtendedTrace : List CohortStage → CohortWord → CohortWord → RetreatHistory → Prop
  | empty (word : CohortWord) : ExtendedTrace [] word word []
  | next {s rest a b c retreat history}
      (valid : RealizedPulse s a b retreat) (noRightwards : a.2 ≤ -4)
      (start : s.age=1 → a.1=0x1cb ∧ retreat=0)
      (later : ExtendedTrace rest b c history) :
      ExtendedTrace (s::rest) a c (if retreat=0 then history else (s.age-1,retreat)::history)

theorem fullTraceCovered {path a b history} (real : ExtendedTrace path a b history) :
    (a,history) ∈ extendAll path (b,[]) := by
  induction real with
  | empty => simp [extendAll]
  | @next s rest a b c retreat h valid bound start trace ih =>
    apply List.mem_flatMap.mpr
    refine ⟨(b,h), ih, ?_⟩
    unfold extendBackward
    apply List.mem_filterMap.mpr
    refine ⟨(a,retreat), pathCanBeInverted valid, ?_⟩
    by_cases age : s.age=1
    · simp [bound,age,(start age).1,(start age).2]
    · simp [bound,age]

def endWord (span : Nat) : CohortWord := (2^span-1,-3*((span:Int)-1)-4)

def extendedResults : List (Nat × Int × RetreatHistory) :=
  (List.range 38).flatMap fun j =>
    let span := j+1
    (extendAll extendedStages (endWord span,[])).map fun result =>
      (span,result.1.2,result.2)

def solePath : RetreatHistory := [(6,1),(8,1),(13,1),(15,3),(19,2),(23,1),(26,4),(32,2)]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem onlyRegularSixPassHistory : extendedResults = [(16,-4,solePath)] := by decide +kernel

theorem packedSixPassRequiresHistory {span : Nat} {a : CohortWord} {history : RetreatHistory}
    (range : 1≤span ∧ span≤38)
    (trace : ExtendedTrace extendedStages a (endWord span) history) :
    span=16 ∧ a.2 = -4 ∧ history=solePath := by
  have member : (span,a.2,history) ∈ extendedResults := by
    apply List.mem_flatMap.mpr
    have hs : span-1+1=span := by omega
    refine ⟨span-1,List.mem_range.mpr (by omega),?_⟩
    rw [hs]
    exact List.mem_map.mpr ⟨(a,history),fullTraceCovered trace,rfl⟩
  rw [onlyRegularSixPassHistory] at member
  simpa using member

#print axioms fullTraceCovered
#print axioms onlyRegularSixPassHistory
#print axioms packedSixPassRequiresHistory

end Holdout696.PairedClocks
