import OrientedData
import LateInterface
import LateWindow
import WideFrame
import WideSemantics
import LateExport

namespace Holdout696.Wide

def selected121 (i : Nat) : List Bool := bits (words121.getD i "")

def admitted121 (q : State) (w : List Bool) : Bool :=
  let first := (nextZero w 0).getD 121
  match q with
  | .a => true
  | .b => first%3 != 1
  | .d => first%3 != 0
  | _ => false

def lookup121 (i : Nat) (q : State) : Option (Nat × Nat) :=
  (transitions121.getD i []).getD (stateCode q) none

def cursor121 (q : State) (w : List Bool) : Cursor :=
  ⟨0, WideFrame.fromCut 121 (effective q w) w⟩

def report121 (q : State) (w : List Bool) : Option (List Bool × Nat × Nat) :=
  (scan 500 (cursor121 q w)).bind fun (_, _, r) =>
    match r with
    | .finish e => some (e.suffix.drop (e.rightRecord-120), e.rightRecord, e.suffix.length)
    | .stopped _ => none

def good121 (i : Nat) (q : State) : Prop :=
  if admitted121 q (selected121 i) then
    match lookup121 i q with
    | none => False
    | some (j, g) => j < 19 ∧ (g = 0 ∨ g = 2) ∧
        report121 q (selected121 i) = some (selected121 j, 120+g, 121+g)
  else lookup121 i q = none

instance (i : Nat) (q : State) : Decidable (good121 i q) := by
  unfold good121
  split
  · split <;> infer_instance
  · infer_instance

def row121 (i : Nat) : Prop :=
  let w := selected121 i
  let k := coreIndex.getD i 510
  w.length = 121 ∧ w.drop 2 = word data k ∧ k ≠ 411 ∧ k ≠ 496 ∧
  (k = 397 → w.take 4 = [true,true,true,true]) ∧
  noTypeTwo (w.take 116) false 0 = true ∧ (w.take 9).contains false = true ∧
  good121 i .a ∧ good121 i .b ∧ good121 i .d

instance (i : Nat) : Decidable (row121 i) := by unfold row121; infer_instance

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem rows0 : ∀ i : Fin 5, row121 i.val := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem rows5 : ∀ i : Fin 5, row121 (5+i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem rows10 : ∀ i : Fin 5, row121 (10+i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem rows15 : ∀ i : Fin 4, row121 (15+i.val) := by decide +kernel

theorem checked121 (j : Nat) (hj : j < 19) : row121 j := by
  by_cases h5 : j < 5
  · exact rows0 ⟨j,h5⟩
  by_cases h10 : j < 10
  · have he : 5+(j-5)=j := by omega
    simpa only [he] using rows5 ⟨j-5,by omega⟩
  by_cases h15 : j < 15
  · have he : 10+(j-10)=j := by omega
    simpa only [he] using rows10 ⟨j-10,by omega⟩
  have he : 15+(j-15)=j := by omega
  simpa only [he] using rows15 ⟨j-15,by omega⟩

theorem oriented_checked_admissible (i : Nat) (hi : i < 19) (q : State)
    (allow : admitted121 q (selected121 i) = true) :
    ∃ k g, lookup121 i q = some (k,g) ∧ k < 19 ∧ (g = 0 ∨ g = 2) ∧
      report121 q (selected121 i) = some (selected121 k, 120+g, 121+g) := by
  have row := checked121 i hi
  unfold row121 at row
  have rule : good121 i q := by
    cases q with
    | a => exact row.2.2.2.2.2.2.2.1
    | b => exact row.2.2.2.2.2.2.2.2.1
    | d => exact row.2.2.2.2.2.2.2.2.2
    | c | e | f => contradiction
  unfold good121 at rule
  rw [allow] at rule
  cases h : lookup121 i q with
  | none => simp [h] at rule
  | some found =>
    rcases found with ⟨j,g⟩
    simp [h] at rule
    exact ⟨j,g,rfl,rule⟩

theorem local121 {q : State} {w target : List Bool} {g : Nat}
    (hr : report121 q w = some (target,120+g,121+g)) :
    ∃ n e, e.suffix.drop g = target ∧ e.rightRecord = 120+g ∧ e.suffix.length = 121+g ∧
      ∀ cut l, run n (place cut l (cursor121 q w).config) = some (returnAt cut l e) := by
  unfold report121 at hr
  cases h : scan 500 (cursor121 q w) with
  | none => simp [h] at hr
  | some ans =>
    rcases ans with ⟨n, seen, r⟩
    cases r with
    | stopped => simp [h] at hr
    | finish e =>
      simp [h] at hr
      have eg : e.rightRecord-120=g := by omega
      exact ⟨n,e,by simpa only [eg] using hr.1,hr.2.1,hr.2.2,
        fun cut l => scan_frame (show insidePosition (cursor121 q w) by rfl) h cut l⟩

theorem actual121 {q : State} {w target : List Bool} {g : Nat} (cut : Int) (l : List Bool)
    (hr : report121 q w = some (target,120+g,121+g)) :
    ∃ n e, e.suffix.drop g = target ∧ e.rightRecord = 120+g ∧ e.suffix.length = 121+g ∧
      run n (place cut (if q = .a then true :: l else l) (WideFrame.fromCut 121 q w)) =
      some (returnAt cut (settledLeft q w l) e) := by
  obtain ⟨n,e,he,hrec,hlen,hraw⟩ := local121 hr
  by_cases ha : q = .a
  · subst q
    cases w with
    | nil =>
      exact ⟨n,e,he,hrec,hlen,by simpa [cursor121, effective, settledLeft] using hraw cut (true::l)⟩
    | cons bit tail =>
      cases bit
      · exact ⟨n,e,he,hrec,hlen,by simpa [cursor121, effective, settledLeft] using hraw cut (true::l)⟩
      · refine ⟨2+n,e,he,hrec,hlen,?_⟩
        simp only [ite_true, settledLeft, List.headD_cons, Bool.not_true]
        rw [run_add, WideFrame.guarded_a1_echo]
        simpa [cursor121, effective] using hraw cut (false::l)
  · exact ⟨n,e,he,hrec,hlen,by simpa [cursor121, effective, settledLeft, ha] using hraw cut l⟩

def interface121 (w : List Bool) : Bool :=
  (w.headD true || neighboringSurvives w 0) &&
  (match firstDouble (w.take 12) 0 with
   | none => true
   | some q => neighboringSurvives w (q+1))

def mayExport121 (w : List Bool) : Bool :=
  let w := w ++ [false,false,false]
  match firstDouble w 0 with
  | none => false
  | some q =>
    let holes := ((List.range (q+1)).filter (fun j => !(w.getD j true))).reverse
    let block := holes.takeWhile (fun j => j%3 == q%3)
    block.getLastD 121 < 3 && packedDescending block

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem interface121_exact : ∀ i : Fin 19,
    interface121 (selected121 i.val) = true ∧
    mayExport121 (selected121 i.val) = (i.val == 12) ∧
    (i.val = 12 → firstDouble (selected121 i.val) 0 = some 1) := by
  decide +kernel

def recurrentNext (i : Nat) : Nat :=
  match i with
  | 5 => 7
  | 6 => 5
  | 18 => 6
  | _ => i+1

def recurrentGrowth (i : Nat) : Nat :=
  if i = 6 ∨ i = 18 then 2 else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cycle121 : ∀ i : Fin 19,
    5 ≤ i.val →
    ∀ q : Fin 3,
      let input := (transitions121.getD i.val []).getD q.val none
      input.isSome = true → input = some (recurrentNext i.val,recurrentGrowth i.val) := by
  decide +kernel

theorem cycle121_length_and_growth :
    let walk := List.range 14
    walk.foldl (fun j _ => recurrentNext j) 5 = 5 ∧
    (walk.foldl (fun (j,total) _ => (recurrentNext j,total+recurrentGrowth j)) (5,0)).2 = 4 := by
  decide +kernel

#print axioms checked121
#print axioms oriented_checked_admissible
#print axioms actual121
#print axioms interface121_exact
#print axioms cycle121

end Holdout696.Wide

