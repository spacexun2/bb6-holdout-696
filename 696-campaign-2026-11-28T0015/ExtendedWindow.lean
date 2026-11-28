import WindowData

namespace Holdout696.ExtendedWindow

def selected (j : Nat) : List Bool := bits (labels.getD j "")

def code (q : State) : Nat :=
  match q with
  | .a => 0
  | .b => 1
  | .d => 2
  | .f => 3
  | _ => 4

def edgeFor (q : State) (j : Nat) : Edge :=
  (table.getD j []).getD (code q) (.fatal 0)

def effective (q : State) (w : List Bool) : State :=
  if q = .a ∧ w.headD false = true then .d else q

def model (q : State) (j : Nat) : Inside :=
  fromWindow (effective q (selected j)) (selected j)

def exitReport (q : State) (j : Nat) : Option (List Bool × Nat × Nat) :=
  (visit 400 (model q j)).map fun (_, e) => (finalWindow e, e.rightRecord, e.suffix.length)

def stopped (q : State) (j p : Nat) : Inside :=
  (stay p (model q j)).getD (model q j)

def edgeCorrect (q : State) (j : Nat) : Edge → Prop
  | .next k g => k < 35 ∧ (g = 0 ∨ g = 2) ∧
      exitReport q j = some (selected k, 99+g, 100+g)
  | .fatal p => q = .f ∧ stay p (model q j) = some (stopped q j p) ∧
      (stopped q j p).passed.length = p ∧ (stopped q j p).state = .f ∧
      (stopped q j p).right.headD false = false

instance (q : State) (j : Nat) (e : Edge) : Decidable (edgeCorrect q j e) := by
  cases e <;> unfold edgeCorrect <;> infer_instance

def rowCorrect (i : Nat) : Prop :=
  (selected i).length = 100 ∧
  edgeCorrect .a i (edgeFor .a i) ∧ edgeCorrect .b i (edgeFor .b i) ∧
  edgeCorrect .d i (edgeFor .d i) ∧ edgeCorrect .f i (edgeFor .f i)

instance (i : Nat) : Decidable (rowCorrect i) := by unfold rowCorrect; infer_instance

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch0 : ∀ i : Fin 5, rowCorrect (0 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch1 : ∀ i : Fin 5, rowCorrect (5 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch2 : ∀ i : Fin 5, rowCorrect (10 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch3 : ∀ i : Fin 5, rowCorrect (15 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch4 : ∀ i : Fin 5, rowCorrect (20 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch5 : ∀ i : Fin 5, rowCorrect (25 + i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem batch6 : ∀ i : Fin 5, rowCorrect (30 + i.val) := by decide +kernel

theorem every_row (j : Nat) (hj : j < 35) : rowCorrect j := by
  by_cases h0 : j < 5
  · have e : 0 + (j - 0) = j := by omega
    simpa only [e] using batch0 ⟨j - 0, by omega⟩
  by_cases h1 : j < 10
  · have e : 5 + (j - 5) = j := by omega
    simpa only [e] using batch1 ⟨j - 5, by omega⟩
  by_cases h2 : j < 15
  · have e : 10 + (j - 10) = j := by omega
    simpa only [e] using batch2 ⟨j - 10, by omega⟩
  by_cases h3 : j < 20
  · have e : 15 + (j - 15) = j := by omega
    simpa only [e] using batch3 ⟨j - 15, by omega⟩
  by_cases h4 : j < 25
  · have e : 20 + (j - 20) = j := by omega
    simpa only [e] using batch4 ⟨j - 20, by omega⟩
  by_cases h5 : j < 30
  · have e : 25 + (j - 25) = j := by omega
    simpa only [e] using batch5 ⟨j - 25, by omega⟩
  have e : 30 + (j - 30) = j := by omega
  simpa only [e] using batch6 ⟨j - 30, by omega⟩

def lead (q : State) (l : List Bool) : List Bool :=
  if q = .a then true :: l else l

def afterLead (q : State) (w l : List Bool) : List Bool :=
  if q = .a then (!w.headD false) :: l else l

theorem direct_visit {q : State} {j k g : Nat}
    (h : edgeCorrect q j (.next k g)) :
    ∃ n e, 0 < n ∧ finalWindow e = selected k ∧ e.rightRecord = 99+g ∧
      e.suffix.length = 100+g ∧ visit 400 (model q j) = some (n, e) := by
  have hreport := h.2.2
  unfold exitReport at hreport
  cases hv : visit 400 (model q j) with
  | none => simp [hv] at hreport
  | some val =>
    rcases val with ⟨n, e⟩
    simp [hv] at hreport
    have hn : 0 < n := by
      unfold visit at hv
      split at hv
      · contradiction
      · simp at hv; omega
      · rename_i v _
        cases hrec : visit 399 v with
        | none => simp [hrec] at hv
        | some res => cases res; simp [hrec] at hv; omega
    exact ⟨n, e, hn, hreport.1, hreport.2.1, hreport.2.2, rfl⟩

/-- A checked nonfatal edge is a raw Turing-machine visit at every translated
    cut and for arbitrary exterior. A has the guard written by the entering D1. -/
theorem raw_successor {q : State} {j k g : Nat}
    (h : edgeCorrect q j (.next k g)) (cut : Int) (l : List Bool) :
    ∃ n e, 0 < n ∧ finalWindow e = selected k ∧ e.rightRecord = 99+g ∧
      e.suffix.length = 100+g ∧
      run n (place cut (lead q l) (fromWindow q (selected j))) =
        some (returnAt cut (afterLead q (selected j) l) e) := by
  obtain ⟨n, e, hn, hw, hr, hlen, hv⟩ := direct_visit h
  by_cases ha : q = .a
  · subst q
    cases hword : selected j with
    | nil =>
      have he : model .a j = fromWindow .a (selected j) := by
        simp [model, effective, hword]
      rw [he] at hv
      exact ⟨n, e, hn, hw, hr, hlen, by
        simpa [lead, afterLead, hword] using visit_frame hv cut (true :: l)⟩
    | cons b w =>
      cases b
      · have he : model .a j = fromWindow .a (selected j) := by
          simp [model, effective, hword]
        rw [he] at hv
        exact ⟨n, e, hn, hw, hr, hlen, by
          simpa [lead, afterLead, hword] using visit_frame hv cut (true :: l)⟩
      · have he : model .a j = fromWindow .d (true :: w) := by simp [model, effective, hword]
        rw [he] at hv
        refine ⟨2+n, e, by omega, hw, hr, hlen, ?_⟩
        simp [lead, afterLead]
        rw [run_add, absorbEcho]
        exact visit_frame hv cut (false :: l)
  · have he : model q j = fromWindow q (selected j) := by simp [model, effective, ha]
    rw [he] at hv
    exact ⟨n, e, hn, hw, hr, hlen, by
      simpa [lead, afterLead, ha] using visit_frame hv cut l⟩

theorem raw_fatal {q : State} {j p : Nat} (h : edgeCorrect q j (.fatal p))
    (cut : Int) (l : List Bool) :
    ∃ c, run p (place cut l (fromWindow q (selected j))) = some c ∧
      c.head = cut + p ∧ c.state = .f ∧ c.right.headD false = false ∧ step c = none := by
  obtain ⟨rfl, hs, ht, hq, hb⟩ := h
  have he : model .f j = fromWindow .f (selected j) := by simp [model, effective]
  rw [he] at hs
  let t := stopped .f j p
  refine ⟨place cut l t, stay_frame hs cut l, ?_, hq, hb, ?_⟩
  · change cut + (stopped .f j p).passed.length = cut+p
    rw [ht]
  · change (do
      let a ← rule t.state (t.right.headD false)
      match a.move with
      | .left => some _
      | .right => some _) = none
    change t.state = .f at hq
    change t.right.headD false = false at hb
    rw [hq, hb]
    rfl

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem shape :
    ((List.range 35).map selected).Nodup ∧
    (∀ i : Fin 12, selected i.val = window i) ∧
    (∀ i : Fin 35,
      (match edgeFor .f i.val with
      | .next _ _ => none
      | .fatal p => some p) =
        (if i.val = 7 then some 6 else if i.val = 14 ∨ i.val = 19 then some 0
          else if i.val = 33 then some 3 else none)) := by decide +kernel

def ranks : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 19, 2, 20, 18, 1, 17, 16, 14, 15, 13,
   12, 11, 10, 22, 9, 8, 7, 6, 5, 4, 3, 2]

def recoveryRank (i : Nat) : Nat := ranks.getD i 0

def rankEdge (i : Nat) (q : State) : Prop :=
  match edgeFor q i with
  | .next j _ => j < 35 ∧
      ((recoveryRank i = 0 ∧ recoveryRank j = 0) ∨ recoveryRank j < recoveryRank i)
  | .fatal _ => False

instance (i : Nat) (q : State) : Decidable (rankEdge i q) := by
  unfold rankEdge
  split <;> infer_instance

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem rank_table : ∀ i : Fin 35,
    recoveryRank i.val ≤ 22 ∧ (recoveryRank i.val = 0 ↔ i.val < 12) ∧
    rankEdge i.val .a ∧ rankEdge i.val .b ∧ rankEdge i.val .d := by
  decide +kernel

def ordinaryEntrance (q : State) : Prop := q = .a ∨ q = .b ∨ q = .d

inductive OrdinaryPath : Nat → Nat → Nat → Prop
  | nil (i : Nat) : OrdinaryPath 0 i i
  | visit {n i j k g : Nat} {q : State} :
      ordinaryEntrance q → edgeFor q i = .next k g →
      OrdinaryPath n k j → OrdinaryPath (n+1) i j

theorem rank_after_path {n i j : Nat} (path : OrdinaryPath n i j) (hi : i < 35) :
    j < 35 ∧ recoveryRank j ≤ recoveryRank i - n := by
  induction path with
  | nil i => exact ⟨hi, by omega⟩
  | @visit n i j k g q hq he _ ih =>
    have row := rank_table ⟨i, hi⟩
    have hx : rankEdge i q := by
      rcases hq with rfl | rfl | rfl
      · exact row.2.2.1
      · exact row.2.2.2.1
      · exact row.2.2.2.2
    unfold rankEdge at hx
    rw [he] at hx
    obtain ⟨hj, bound⟩ := ih hx.1
    refine ⟨hj, ?_⟩
    rcases hx.2 with ⟨zero_i, zero_k⟩ | shrink <;> omega

/-- Every run of 22 ordinary active entries has returned the right window
    to the original 12 states. Trips remaining left of the cut do not count. -/
theorem recovered {i j : Nat} (hi : i < 35) (path : OrdinaryPath 22 i j) : j < 12 := by
  obtain ⟨hj, bound⟩ := rank_after_path path hi
  have hmax := (rank_table ⟨i, hi⟩).1
  change recoveryRank i ≤ 22 at hmax
  have hz : recoveryRank j = 0 := by omega
  exact (rank_table ⟨j, hj⟩).2.1.mp hz

#print axioms every_row
#print axioms shape
#print axioms raw_successor
#print axioms raw_fatal
#print axioms recovered

end Holdout696.ExtendedWindow

