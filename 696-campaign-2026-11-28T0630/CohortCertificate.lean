import SourceOutlet

namespace Holdout696.PairedClocks

/-- A visible source pulse in physical coordinates relative to the companion's
initial cut. Degree is the upper bound before this pulse. -/
structure CohortStage where
  age : Nat
  row : Nat
  cut : Nat
  rightEnd : Nat
  degree : Nat
  retreat : Nat
  bandside : Nat
  deriving DecidableEq

def stages : List CohortStage := [
  ⟨0,1031,0,35,12,0,0x1cb⟩,
  ⟨1,1032,0,35,13,0,0x25d⟩,
  ⟨2,1033,0,35,14,0,0x6e7⟩,
  ⟨3,1034,2,35,15,1,0xb29⟩,
  ⟨4,1035,2,32,15,0,0x6bd⟩,
  ⟨5,1004,2,32,16,0,0x3c7⟩,
  ⟨6,1006,2,32,17,0,0x449⟩,
  ⟨7,1007,4,32,18,0,0xdb⟩,
  ⟨8,1008,4,32,19,1,0x16d⟩,
  ⟨9,1009,4,29,19,0,0x1db⟩,
  ⟨10,1010,4,29,20,0,0x6d⟩,
  ⟨11,1011,4,29,21,0,0xb7⟩,
  ⟨12,1012,4,29,22,1,0x1d9⟩,
  ⟨13,1013,4,26,22,0,0x35⟩,
  ⟨14,1014,4,26,23,0,0x5f⟩,
  ⟨15,1015,4,26,24,1,0xe1⟩,
  ⟨16,1016,4,23,24,0,0x11⟩,
  ⟨17,1017,4,23,25,0,0x33⟩,
  ⟨18,1018,4,23,26,1,0x55⟩,
  ⟨19,1019,4,20,26,0,0x3f⟩,
  ⟨20,1020,4,20,27,0,0x1⟩,
  ⟨21,1021,4,20,28,2,0x3⟩,
  ⟨22,1022,4,14,27,0,0x1⟩,
  ⟨23,1023,4,14,28,0,0x3⟩,
  ⟨24,1024,4,14,29,0,0x5⟩,
  ⟨25,1025,4,14,30,4,0xf⟩,
  ⟨26,1026,4,2,27,0,0⟩,
  ⟨27,1027,4,2,28,0,0⟩,
  ⟨28,1028,4,2,29,0,0⟩,
  ⟨29,1029,4,2,30,0,0⟩,
  ⟨30,1030,4,2,31,0,0⟩]

def blockInBand (row cut tip : Nat) : Nat :=
  if tip<cut then 0
  else
    let holes := (List.range (tip-cut+1)).filter fun j =>
      (row96 row).mask.testBit (95-(tip-j-cut))
    ((holes.takeWhile (fun j => j%3 == 0)).map (fun j => (1:Nat) <<< (j/3))).sum

def runAtTail (word : Nat) : Nat :=
  (((word+1) &&& ((1 <<< 64)-(word+1))).log2)

def pulseCase (s : CohortStage) : Bool :=
  if s.rightEnd≥s.cut+96 then false
  else
    let pair := firstPair96 (row96 s.row).mask
    match pair with
    | none => s.retreat == 0
    | some d =>
      let marker := s.cut+96-d
      if marker == s.rightEnd then
        s.retreat == runAtTail s.bandside && s.retreat>0 &&
        (s.row==1025 || s.rightEnd-3*s.retreat>=s.cut)
      else s.retreat==0 && marker>s.rightEnd

def followsStage (a b : CohortStage) : Bool :=
  b.age==a.age+1 && b.row==(row96 a.row).main &&
  b.cut==a.cut+pulseGrowth a.row &&
  b.rightEnd==a.rightEnd-3*a.retreat && b.degree==a.degree+1-a.retreat

set_option maxRecDepth 44000 in
set_option maxHeartbeats 0 in
theorem sourceResidenceData :
    departedCompanion = 0x11cb ∧
    stages.head? = some ⟨0,1031,0,35,12,0,0x1cb⟩ ∧
    stages.all (fun s => pulseCase s && s.bandside == blockInBand s.row s.cut s.rightEnd) = true ∧
    (stages.zip (stages.drop 1)).all (fun (a,b) => followsStage a b) = true ∧
    followsStage ⟨30,1030,4,2,31,0,0⟩ ⟨31,1031,4,2,32,0,0⟩ = true ∧
    (stages.filter (fun s => s.retreat>0)).all
      (fun s => (s.rightEnd:Int)-3*((s.retreat:Int)-1)-4 > -2) = true ∧
    ([1026,1027,1028,1029,1030].map fun i => (holesAtOutlet i 20).head?) =
      [some 14,some 11,some 8,some 5,some 2] := by decide +kernel

def lowMask (width word : Nat) : Nat := word % (1 <<< width)
def passWord (word : Nat) : Nat := word ^^^ (word <<< 1)
def doubledStride (distance word : Nat) : Nat := word ^^^ (word <<< distance)

def transferWord (r word : Nat) : Nat :=
  if r=0 then passWord word else (passWord word ^^^ 1) >>> r

def division (word : Nat) : Option Nat :=
  let inverse := [1,2,4,8,16,32].foldl (fun v distance => doubledStride distance v) word
  let q := lowMask 64 inverse
  if passWord q == word then some q else none

private theorem shiftDistributes (a b d : Nat) :
    (a ^^^ b) <<< d = (a <<< d) ^^^ (b <<< d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : d≤j <;> simp [Nat.testBit_shiftLeft,Nat.testBit_xor,h]

theorem doubleStrideSquare (d w : Nat) :
    doubledStride d (doubledStride d w) = doubledStride (d+d) w := by
  unfold doubledStride
  rw [shiftDistributes,Nat.shiftLeft_add,Nat.xor_assoc,
    ← Nat.xor_assoc (w <<< d),Nat.xor_self,Nat.zero_xor]

theorem divisionInvertsPass (w : Nat) (fits : w<2^64) :
    division (passWord w) = some w := by
  have product :
      [1,2,4,8,16,32].foldl (fun v d => doubledStride d v) (passWord w) =
        doubledStride 64 w := by
    simp only [List.foldl_cons,List.foldl_nil,show passWord w = doubledStride 1 w from rfl]
    repeat' rw [doubleStrideSquare]
  have low : lowMask 64 (doubledStride 64 w) = w := by
    change (w ^^^ (w <<< 64)) % (2^64) = w
    rw [Nat.xor_mod_two_pow,Nat.shiftLeft_eq,Nat.mod_eq_of_lt fits]
    simp
  simp [division,product,low]

open BandExtension

theorem editsBeyondProjection (n word degree : Nat) (high : n≤degree) :
    sameBelow n (word ^^^ (1 <<< degree)) word := by
  intro j hj
  have h : ¬ degree≤j := by omega
  simp [Nat.testBit_shiftLeft,h]

theorem transferRestrictsPrefix {n a b : Nat} (agree : sameBelow n a b) (cut : Nat) :
    sameBelow (n-cut) (transferWord cut a) (transferWord cut b) := by
  have first : sameBelow n (passWord a) (passWord b) :=
    xor_sameBelow agree (shift_sameBelow agree 1)
  by_cases noCut : cut=0
  · simpa [transferWord,noCut] using first
  have flip : sameBelow n (passWord a ^^^ 1) (passWord b ^^^ 1) :=
    xor_sameBelow first (fun _ _ => rfl)
  intro j hj
  simp [transferWord,noCut,Nat.testBit_shiftRight,flip (cut+j) (by omega)]

def bandPrefix (left right word : Nat) : Nat :=
  if left>right then 0 else lowMask ((right-left)/3+1) word

/-- Euclidean retreat paths track the exterior predecessor's exact rightmost
hole in the cases where it survives. History stores only the optional left
cuts of the receiving cohort and the simultaneous right retreats. -/
abbrev CohortWord := Nat × Int
abbrev RetreatHistory := List (Nat × Nat)

def pulseAdmits (s : CohortStage) (before : Nat) (pred : Int) : Bool :=
  let left : Int := (s.rightEnd:Int)-3*(before.log2:Int)
  before.testBit 0 && before.log2 ≤ s.degree &&
  (s.retreat==0 || runAtTail before == s.retreat) &&
  bandPrefix s.cut s.rightEnd before == s.bandside &&
  (s.row != 1025 || bandPrefix (s.cut-3) s.rightEnd before == s.bandside) &&
  left-pred≥4

def waitingOptions (s : CohortStage) (before : Nat) (pred : Int) :
    List (CohortWord × Nat) :=
  let alternatives := List.range (((-2-pred).toNat)/3)
  let hasLeft := alternatives.filterMap fun (k : Nat) =>
    let earlier := pred+3*((k+1:Nat):Int)
    let hole := earlier+1
    let degree := ((s.rightEnd:Int)-hole).toNat/3
    if hole < (s.cut:Int) && before.log2 < degree && degree ≤ s.degree then
      some ((before ^^^ ((1:Nat) <<< degree),earlier),k+1)
    else none
  ((before,pred),0)::hasLeft

def inverseCohort (s : CohortStage) (after : CohortWord) : List (CohortWord × Nat) :=
  let (word,pred) := after
  let input := (word <<< s.retreat) ^^^ (if s.retreat=0 then 0 else 1)
  match division input with
  | none => []
  | some before => if pulseAdmits s before pred then waitingOptions s before pred else []

structure RealizedPulse (s : CohortStage) (before after : CohortWord) (retreat : Nat) : Prop where
  atStart : s.age=0 → before=(0x11cb,-2)
  existsIntermediate : ∃ word : Nat, word < 2^64 ∧
    pulseAdmits s word after.2 = true ∧ (before,retreat) ∈ waitingOptions s word after.2 ∧
    passWord word = (after.1 <<< s.retreat) ^^^ (if s.retreat=0 then 0 else 1)

theorem pathCanBeInverted {s : CohortStage} {a b : CohortWord} {r : Nat}
    (h : RealizedPulse s a b r) : (a,r) ∈ inverseCohort s b := by
  obtain ⟨word,fits,guard,before,equation⟩ := h.existsIntermediate
  rcases b with ⟨wordAfter,pred⟩
  simp only [inverseCohort]
  rw [← equation,divisionInvertsPass _ fits]
  simp [guard,before]

def undoHistory (s : CohortStage) (after : CohortWord × RetreatHistory) :
    List (CohortWord × RetreatHistory) :=
  (inverseCohort s after.1).filterMap fun (word,retreat) =>
    if s.age == 0 && word != (0x11cb,-2) then none
    else some (word,if retreat=0 then after.2 else (s.age,retreat)::after.2)

def undoAll : List CohortStage → (CohortWord × RetreatHistory) →
    List (CohortWord × RetreatHistory)
  | [], result => [result]
  | s::rest, result => (undoAll rest result).flatMap (undoHistory s)

inductive Realized : List CohortStage → CohortWord → CohortWord → RetreatHistory → Prop
  | empty (word : CohortWord) : Realized [] word word []
  | next {s rest a b c retreat history} : RealizedPulse s a b retreat →
      Realized rest b c history →
      Realized (s::rest) a c (if retreat=0 then history else (s.age,retreat)::history)

theorem traceCanBeInverted {path : List CohortStage} {a b : CohortWord} {h : RetreatHistory}
    (valid : Realized path a b h) : (a,h) ∈ undoAll path (b,[]) := by
  induction valid with
  | empty => simp [undoAll]
  | @next s rest a b c retreat h previous later ih =>
    apply List.mem_flatMap.mpr
    refine ⟨(b,h),ih,?_⟩
    unfold undoHistory
    apply List.mem_filterMap.mpr
    refine ⟨(a,retreat),pathCanBeInverted previous,?_⟩
    by_cases hage : s.age=0
    · simp [hage,previous.atStart hage]
    · simp [hage]

def historyFromPacked (span : Nat) : List RetreatHistory :=
  let final : CohortWord := (2^span-1,2-3*((span:Int)-1)-4)
  let earlier := undoAll stages (final,[])
  earlier.map Prod.snd

def historiesForShared : List (Nat × RetreatHistory) :=
  (List.range 33).flatMap fun n => (historyFromPacked (n+1)).map (fun path => (n+1,path))

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem onlyDangerousHistory :
    historiesForShared = [(16,[(0,1),(5,1),(9,1),(11,1),(13,4),(19,1),(22,2),(26,4)])] :=
  by decide +kernel

theorem packedFoldRequiresHistory {span : Nat} {history : RetreatHistory}
    (spanRange : 1≤span ∧ span≤33)
    (valid : Realized stages (0x11cb,-2) (2^span-1,2-3*((span:Int)-1)-4) history) :
    span=16 ∧ history=[(0,1),(5,1),(9,1),(11,1),(13,4),(19,1),(22,2),(26,4)] := by
  have inverted := traceCanBeInverted valid
  have h : (span,history) ∈ historiesForShared := by
    apply List.mem_flatMap.mpr
    have hspan : span-1+1=span := by omega
    refine ⟨span-1,List.mem_range.mpr (by omega),?_⟩
    rw [hspan]
    apply List.mem_map.mpr
    refine ⟨history,?_ ,rfl⟩
    apply List.mem_map.mpr
    exact ⟨((0x11cb,-2),history),inverted,rfl⟩
  rw [onlyDangerousHistory] at h
  simpa using h

def advanceProjection (width start : Nat) : Nat :=
  (stages.foldl (fun (word,depth) s =>
    let n := depth-s.retreat
    (lowMask n (transferWord s.retreat word),n)) (start,width)).1

def advanceNoLeft (start : Nat) : Nat :=
  stages.foldl (fun word s => transferWord s.retreat word) start

theorem mandatoryEarlyClipGivesDoubleTail : advanceProjection 13 0x1cb = 3 := by decide +kernel

/-- If the earlier retreat is at least two, later left cuts cannot touch the
extra initial column. The next retreat is exactly two. -/
theorem protectedExtraColumnGivesExactlyTwo :
    advanceProjection 14 0x1cb = 3 := by decide +kernel

theorem noPredecessorAlternative :
    advanceNoLeft 0x11cb = 0x1e8de090d ∧
    let p := advanceNoLeft 0x11cb
    let q := fullPassWord 5 (transferWord 1 p)
    let r := fullPassWord 4 (transferWord 1 q)
    runAtTail p=1 ∧ runAtTail q=1 ∧ runAtTail r=2 := by decide +kernel

#print axioms sourceResidenceData
#print axioms divisionInvertsPass
#print axioms transferRestrictsPrefix
#print axioms onlyDangerousHistory
#print axioms packedFoldRequiresHistory
#print axioms mandatoryEarlyClipGivesDoubleTail
#print axioms protectedExtraColumnGivesExactlyTwo
#print axioms noPredecessorAlternative

end Holdout696.PairedClocks
