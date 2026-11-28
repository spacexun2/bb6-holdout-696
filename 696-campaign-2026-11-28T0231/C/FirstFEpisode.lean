import TapeEquiv

namespace Holdout696.FirstFEpisode

open TripTransducer (atHead cellsKey tapeKey TapeKey step_respects_key transfer_run)

inductive Outcome where
  | halt | turn | ordinary
  deriving DecidableEq, Repr

def Outcome.delay : Outcome → Nat
  | .halt => 0
  | .turn => 2
  | .ordinary => 3

def Outcome.displacement : Outcome → Int
  | .ordinary => 3
  | _ => 0

def InEpisode (c : Config) : Prop :=
  (c.state = .f ∨ c.state = .b ∨ c.state = .d) ∧ step c ≠ none

/-- A defined path whose configurations strictly before the endpoint are
    still in token control. The endpoint is allowed to be another F. -/
def Segment (start : Config) (n : Nat) (finish : Config) : Prop :=
  run n start = some finish ∧
    ∀ t < n, ∀ c, run t start = some c → InEpisode c

def Terminal (outcome : Outcome) (c : Config) : Prop :=
  match outcome with
  | .halt => c.state = .f ∧ step c = none
  | .turn => c.state = .c
  | .ordinary => c.state = .a

def FirstEnd (start : Config) (n : Nat) (outcome : Outcome) (finish : Config) : Prop :=
  Segment start n finish ∧ Terminal outcome finish

theorem Segment.append {a b c : Config} {n m : Nat}
    (left : Segment a n b) (right : Segment b m c) :
    Segment a (n + m) c := by
  refine ⟨?_, ?_⟩
  · rw [run_add, left.1]
    exact right.1
  · intro t ht mid hmid
    by_cases h : t < n
    · exact left.2 t h mid hmid
    · have ht' : t = n + (t - n) := by omega
      rw [ht', run_add, left.1, Option.bind_some] at hmid
      exact right.2 (t - n) (by omega) mid hmid

theorem Terminal.closed {k : Outcome} {c : Config} (h : Terminal k c) :
    ¬ InEpisode c := by
  cases k <;> simp_all [Terminal, InEpisode]

/-- No later recurrence of F, after either exit, is part of this episode. -/
theorem FirstEnd.unique {start a b : Config} {n m : Nat} {i j : Outcome}
    (ha : FirstEnd start n i a) (hb : FirstEnd start m j b) :
    n = m ∧ i = j ∧ a = b := by
  have hn : n = m := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt fun h => hb.2.closed (ha.1.2 m h b hb.1.1)
    · exact Nat.le_of_not_gt fun h => ha.2.closed (hb.1.2 n h a ha.1.1)
  subst m
  have hc : a = b := Option.some.inj (ha.1.1.symm.trans hb.1.1)
  subst b
  refine ⟨rfl, ?_, rfl⟩
  have ht := ha.2
  have hu := hb.2
  cases i <;> cases j <;> simp_all [Terminal]

/-- The repeated part of the raw episode is precisely F1, B1, D0. -/
theorem crossPacked (l w : List Bool) (h record : Int) :
    Segment (atHead .f h record l (true :: true :: false :: w)) 3
      (atHead .f (h + 3) (max record (h + 3))
        (false :: false :: false :: l) w) := by
  constructor
  · simp [atHead, run, step, rule, Int.add_assoc]
    congr 1 <;> omega
  · intro t ht c hc
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases_t with rfl | rfl | rfl <;>
      simp [atHead, run, step, rule] at hc <;> subst c <;>
      simp [InEpisode, step, rule]

theorem stopOnF0 (l w : List Bool) (h record : Int) :
    FirstEnd (atHead .f h record l (false :: w)) 0 .halt
      (atHead .f h record l (false :: w)) := by
  simp [FirstEnd, Segment, Terminal, atHead, run, step, rule]

theorem stopByB0 (l w : List Bool) (h record : Int) :
    FirstEnd (atHead .f h record l (true :: false :: w)) 2 .turn
      (atHead .c h (max record (h + 1)) l (false :: true :: w)) := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp [atHead, run, step, rule]
  · intro t ht c hc
    have cases_t : t = 0 ∨ t = 1 := by omega
    rcases cases_t with rfl | rfl <;>
      simp [atHead, run, step, rule] at hc <;> subst c <;>
      simp [InEpisode, step, rule]

theorem stopByD1 (l w : List Bool) (h record : Int) :
    FirstEnd (atHead .f h record l (true :: true :: true :: w)) 3 .ordinary
      (atHead .a (h + 3) (max record (h + 3)) (true :: false :: false :: l) w) := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · simp [atHead, run, step, rule, Int.add_assoc]
    congr 1 <;> omega
  · intro t ht c hc
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases_t with rfl | rfl | rfl <;>
      simp [atHead, run, step, rule] at hc <;> subst c <;>
      simp [InEpisode, step, rule]

/-- Input starts one cell after the first hole q of S. An entry e in extras
    encodes an interior inter-hole distance 3(e+1). The next off-lane hole
    is wallGap cells after the last hole of S. Everything beyond it is free. -/
def unread (extras : List Nat) (wallGap : Nat) (tail : List Bool) : List Bool :=
  match extras with
  | [] => List.replicate (wallGap - 1) true ++ false :: tail
  | e :: es => List.replicate (3 * e + 2) true ++ false :: unread es wallGap tail

def packedCount : List Nat → Nat
  | 0 :: es => 1 + packedCount es
  | _ => 0

def outcome (extras : List Nat) (wallGap : Nat) : Outcome :=
  match extras with
  | 0 :: es => outcome es wallGap
  | (_ + 1) :: _ => .ordinary
  | [] => if wallGap = 1 then .halt else if wallGap = 2 then .turn else .ordinary

theorem first_end_from_block (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (h record : Int) :
    let k := outcome extras wallGap
    ∃ finish, FirstEnd (atHead .f h record l (unread extras wallGap tail))
        (3 * packedCount extras + k.delay) k finish ∧
      finish.head = h + 3 * (packedCount extras : Int) + k.displacement := by
  induction extras generalizing l h record with
  | nil =>
    simp only [packedCount, Nat.mul_zero, Nat.zero_add, Int.natCast_zero, Int.mul_zero, Int.add_zero]
    rcases (show wallGap = 1 ∨ wallGap = 2 ∨ 4 ≤ wallGap by omega) with hp | hp | hp
    · subst wallGap
      exact ⟨_, stopOnF0 l tail h record, by simp [atHead, Outcome.displacement, outcome]⟩
    · subst wallGap
      exact ⟨_, stopByB0 l tail h record, by simp [atHead, Outcome.displacement, outcome]⟩
    · obtain ⟨k, hk⟩ : ∃ k, wallGap = k + 4 := ⟨wallGap - 4, by omega⟩
      subst wallGap
      rw [outcome, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hlen : k + 4 - 1 = k + 1 + 1 + 1 := by omega
      simp only [unread, hlen, List.replicate_succ, List.cons_append]
      exact ⟨_, stopByD1 l _ h record, rfl⟩
  | cons e es ih =>
    cases e with
    | zero =>
      obtain ⟨finish, ⟨rest, hend⟩, hhead⟩ :=
        ih (false :: false :: false :: l) (h + 3) (max record (h + 3))
      have prefixStep := crossPacked l (unread es wallGap tail) h record
      change ∃ c, FirstEnd (atHead .f h record l (true :: true :: false :: unread es wallGap tail))
        (3 * (1 + packedCount es) + (outcome es wallGap).delay)
        (outcome es wallGap) c ∧ c.head = _
      have htime : 3 * (1 + packedCount es) + (outcome es wallGap).delay =
          3 + (3 * packedCount es + (outcome es wallGap).delay) := by omega
      rw [htime]
      refine ⟨finish, ⟨prefixStep.append rest, hend⟩, ?_⟩
      simp only [packedCount, outcome, Int.natCast_add, Int.natCast_one]
      omega
    | succ e =>
      have hlen : 3 * (e + 1) + 2 = (3 * e + 2) + 1 + 1 + 1 := by omega
      simp only [unread, hlen, packedCount, outcome, Nat.mul_zero, Nat.zero_add,
        List.replicate_succ, List.cons_append, Int.natCast_zero, Int.mul_zero, Int.add_zero]
      exact ⟨_, stopByD1 l _ h record, rfl⟩

theorem halt_outcome_iff (extras : List Nat) (wallGap : Nat) :
    outcome extras wallGap = .halt ↔ (∀ e ∈ extras, e = 0) ∧ wallGap = 1 := by
  induction extras with
  | nil => by_cases h : wallGap = 1 <;>
      by_cases h' : wallGap = 2 <;> simp_all [outcome]
  | cons e es ih => cases e <;> simp [outcome, ih]

theorem turn_outcome_iff (extras : List Nat) (wallGap : Nat) :
    outcome extras wallGap = .turn ↔ (∀ e ∈ extras, e = 0) ∧ wallGap = 2 := by
  induction extras with
  | nil => by_cases h : wallGap = 1 <;>
      by_cases h' : wallGap = 2 <;> simp_all [outcome]
  | cons e es ih => cases e <;> simp [outcome, ih]

theorem ordinary_outcome_iff (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) :
    outcome extras wallGap = .ordinary ↔ (∃ e ∈ extras, 0 < e) ∨ 4 ≤ wallGap := by
  induction extras with
  | nil =>
    rcases (show wallGap = 1 ∨ wallGap = 2 ∨ 4 ≤ wallGap by omega) with h | h | h
    · simp [outcome, h]
    · simp [outcome, h]
    · rw [outcome, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [h]
  | cons e es ih => cases e <;> simp [outcome, ih]

theorem first_end_iff_outcome (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (h record : Int) (k : Outcome) :
    (∃ n finish, FirstEnd (atHead .f h record l (unread extras wallGap tail)) n k finish) ↔
      outcome extras wallGap = k := by
  obtain ⟨endConfig, first, _⟩ := first_end_from_block extras wallGap wallOffLane l tail h record
  constructor
  · rintro ⟨n, finish, hfinish⟩
    exact (first.unique hfinish).2.1
  · intro hk
    cases hk
    exact ⟨_, endConfig, first⟩

/-- Local iff, with no bound on the number of holes or their separation. -/
theorem first_f_halts_iff (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (h record : Int) :
    (∃ n finish, FirstEnd (atHead .f h record l (unread extras wallGap tail)) n .halt finish) ↔
      (∀ e ∈ extras, e = 0) ∧ wallGap = 1 :=
  (first_end_iff_outcome extras wallGap wallOffLane l tail h record .halt).trans
    (halt_outcome_iff extras wallGap)

theorem first_f_turns_iff (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (h record : Int) :
    (∃ n finish, FirstEnd (atHead .f h record l (unread extras wallGap tail)) n .turn finish) ↔
      (∀ e ∈ extras, e = 0) ∧ wallGap = 2 :=
  (first_end_iff_outcome extras wallGap wallOffLane l tail h record .turn).trans
    (turn_outcome_iff extras wallGap)

theorem first_f_resolves_iff (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (h record : Int) :
    (∃ n finish, FirstEnd (atHead .f h record l (unread extras wallGap tail)) n .ordinary finish) ↔
      (∃ e ∈ extras, 0 < e) ∨ 4 ≤ wallGap :=
  (first_end_iff_outcome extras wallGap wallOffLane l tail h record .ordinary).trans
    (ordinary_outcome_iff extras wallGap wallOffLane)

/-- A gap that actually reached two provides the raw 10 prefix at the B boundary.
    Its closing hole q is at p+1, and the F episode starts at q+1. -/
theorem from_gap_two (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l tail : List Bool) (p record : Int) :
    let k := outcome extras wallGap
    ∃ entry finish,
      run 2 (atHead .b p record l (true :: false :: unread extras wallGap tail)) = some entry ∧
      entry.state = .f ∧ entry.head = p + 2 ∧
      FirstEnd entry (3 * packedCount extras + k.delay) k finish ∧
      finish.head = p + 2 + 3 * (packedCount extras : Int) + k.displacement := by
  obtain ⟨finish, hf, hh⟩ := first_end_from_block extras wallGap wallOffLane
    (false :: false :: l) tail (p + 2) (max record (p + 2))
  exact ⟨_, finish, TripTransducer.f_at_boundary l _ p record, rfl, rfl, hf, hh⟩

theorem step_none_iff_of_key {a b : Config} (h : tapeKey a = tapeKey b) :
    step a = none ↔ step b = none := by
  have heq := step_respects_key a
  rw [h, ← step_respects_key b] at heq
  cases ha : step a <;> cases hb : step b <;> simp_all

theorem FirstEnd.transfer {a b finish : Config} {n : Nat} {k : Outcome}
    (key : tapeKey a = tapeKey b) (ends : FirstEnd b n k finish) :
    ∃ target, FirstEnd a n k target ∧ tapeKey target = tapeKey finish := by
  obtain ⟨target, hrun, hkey⟩ := transfer_run key ends.1.1
  refine ⟨target, ⟨⟨hrun, ?_⟩, ?_⟩, hkey⟩
  · intro t ht mid hm
    obtain ⟨other, ho, hok⟩ := transfer_run key.symm hm
    obtain ⟨hs, hn⟩ := ends.1.2 t ht other ho
    have hstate : other.state = mid.state := congrArg TapeKey.state hok
    rw [hstate] at hs
    exact ⟨hs, fun hnone => hn ((step_none_iff_of_key hok).mpr hnone)⟩
  · have ts : target.state = finish.state := congrArg TapeKey.state hkey
    have terminal := ends.2
    cases k <;> simp_all [Terminal, step_none_iff_of_key hkey]

/-- Version for an arbitrary zipper at the B boundary. Equality of the
    right-cell keys admits a wall (or q itself) in the implicit blank tail. -/
theorem from_raw_gap_two (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l right tail : List Bool) (p record : Int)
    (geometry : cellsKey right = cellsKey (true :: false :: unread extras wallGap tail)) :
    let k := outcome extras wallGap
    ∃ entry finish, run 2 (atHead .b p record l right) = some entry ∧
      entry.state = .f ∧ entry.head = p + 2 ∧
      FirstEnd entry (3 * packedCount extras + k.delay) k finish ∧
      finish.head = p + 2 + 3 * (packedCount extras : Int) + k.displacement := by
  obtain ⟨explicitEntry, explicitEnd, hentry, hs, hp, he, hhead⟩ :=
    from_gap_two extras wallGap wallOffLane l tail p record
  have hk : tapeKey (atHead .b p record l right) =
      tapeKey (atHead .b p record l (true :: false :: unread extras wallGap tail)) := by
    unfold tapeKey atHead
    rw [geometry]
  obtain ⟨entry, hr, hentryKey⟩ := transfer_run hk hentry
  obtain ⟨finish, hf, hfinishKey⟩ := he.transfer hentryKey
  exact ⟨entry, finish, hr, (congrArg TapeKey.state hentryKey).trans hs,
    (congrArg TapeKey.head hentryKey).trans hp, hf,
    (congrArg TapeKey.head hfinishKey).trans hhead⟩

theorem raw_gap_two_end_iff_outcome (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l right tail : List Bool) (p record : Int)
    (geometry : cellsKey right = cellsKey (true :: false :: unread extras wallGap tail))
    (k : Outcome) :
    (∃ entry n finish, run 2 (atHead .b p record l right) = some entry ∧
      FirstEnd entry n k finish) ↔ outcome extras wallGap = k := by
  obtain ⟨entry, finish, hr, _, _, first, _⟩ :=
    from_raw_gap_two extras wallGap wallOffLane l right tail p record geometry
  constructor
  · rintro ⟨other, n, last, hother, ended⟩
    have sameEntry : other = entry := Option.some.inj (hother.symm.trans hr)
    subst other
    exact (first.unique ended).2.1
  · intro hk
    cases hk
    exact ⟨entry, _, finish, hr, first⟩

/-- Direct iff at a real B boundary, with no explicit-blank requirement. -/
theorem raw_gap_two_halts_iff (extras : List Nat) (wallGap : Nat)
    (wallOffLane : wallGap % 3 ≠ 0) (l right tail : List Bool) (p record : Int)
    (geometry : cellsKey right = cellsKey (true :: false :: unread extras wallGap tail)) :
    (∃ entry n finish, run 2 (atHead .b p record l right) = some entry ∧
      FirstEnd entry n .halt finish) ↔ (∀ e ∈ extras, e = 0) ∧ wallGap = 1 :=
  (raw_gap_two_end_iff_outcome extras wallGap wallOffLane l right tail p record geometry .halt).trans
    (halt_outcome_iff extras wallGap)

#print axioms stopOnF0
#print axioms crossPacked
#print axioms stopByB0
#print axioms stopByD1
#print axioms FirstEnd.unique
#print axioms first_end_from_block
#print axioms first_f_halts_iff
#print axioms first_f_turns_iff
#print axioms first_f_resolves_iff
#print axioms from_gap_two
#print axioms from_raw_gap_two
#print axioms raw_gap_two_end_iff_outcome
#print axioms raw_gap_two_halts_iff

end Holdout696.FirstFEpisode
