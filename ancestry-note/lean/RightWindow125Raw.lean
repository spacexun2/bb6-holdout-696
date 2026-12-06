import RightWindow125
import LateAnchor4059
import WideInvariant

namespace Holdout696.RightWindow125

open Wide

set_option maxRecDepth 30000

def outerCut (c : Config) : Int := c.rightRecord - 124

def outside125 (c : Config) : Prop :=
  c.head < outerCut c ∧ c.right.drop (outerCut c - c.head).toNat ∈ windows

/-- The word tested here starts at the physical F1 read, at R - 118. -/
def forbiddenRead (c : Config) : Prop :=
  c.state = .f ∧ c.head = c.rightRecord - 118 ∧
    c.right.headD false = true ∧ c.right.take 119 ∈ badWindows

def safePrefix (n : Nat) (c : Config) : Prop :=
  ∀ t ≤ n, ∀ d, run t c = some d → ¬ forbiddenRead d

private theorem outside_safe {c : Config} (h : outside125 c) : ¬ forbiddenRead c := by
  have hleft := h.1
  unfold outerCut at hleft
  intro bad
  have := bad.2.1
  omega

private theorem outside_step {c d : Config} (h : outside125 c) (hs : step c = some d) :
    outside125 d ∨
      ∃ w q l, w ∈ windows ∧ q ∈ entries ∧
        d = place (outerCut c) l (input w q).config := by
  cases c with
  | mk l r q head record =>
    obtain ⟨hleft, hword⟩ := h
    change head < record - 124 at hleft
    change r.drop (record - 124 - head).toNat ∈ windows at hword
    cases hRule : rule q (r.headD false) with
    | none => simp only [step, hRule, Bind.bind, Option.bind] at hs; contradiction
    | some action =>
      cases action with
      | mk b dir next =>
        cases dir with
        | left =>
          simp only [step, hRule, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hs
          subst d
          refine Or.inl ⟨by change head - 1 < record - 124; omega, ?_⟩
          change (l.headD false :: b :: r.tail).drop
            (record - 124 - (head - 1)).toNat ∈ windows
          have hdrop : (record - 124 - (head - 1)).toNat =
              (record - 124 - head).toNat - 1 + 1 + 1 := by omega
          rw [hdrop, List.drop_succ_cons, List.drop_succ_cons, Wide.drop_tail]
          rwa [show (record - 124 - head).toNat - 1 + 1 =
            (record - 124 - head).toNat by omega]
        | right =>
          simp only [step, hRule, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hs
          subst d
          have hmax : max record (head + 1) = record := by omega
          have hdrop : (record - 124 - (head + 1)).toNat + 1 =
              (record - 124 - head).toNat := by omega
          have htail : r.tail.drop (record - 124 - (head + 1)).toNat ∈ windows := by
            rwa [Wide.drop_tail, hdrop]
          by_cases hit : head + 1 = record - 124
          · right
            have hw : r.tail ∈ windows := by simpa [hit] using htail
            refine ⟨r.tail, next, b :: l, hw, ?_, ?_⟩
            · have hq := right_entry_types hRule (by rfl)
              rcases hq with ⟨rfl, _⟩ | rfl | rfl | rfl <;> simp [entries]
            · simp [place, input, outerCut, hit]
              omega
          · left
            constructor
            · change head + 1 < max record (head + 1) - 124
              rw [hmax]
              omega
            · change r.tail.drop (max record (head + 1) - 124 - (head + 1)).toNat ∈ windows
              rwa [hmax]

private theorem scan_head_safe {i : Cursor} (hi : insidePosition i)
    (h : badRead i = false) (cut : Int) (l : List Bool) :
    ¬ forbiddenRead (place cut l i.config) := by
  intro bad
  obtain ⟨hq, hp, hb, hw⟩ := bad
  change i.config.state = .f at hq
  change cut + (i.config.passed.length : Int) = cut + (i.config.rightRecord : Int) - 118 at hp
  change i.config.right.headD false = true at hb
  change i.config.right.take 119 ∈ badWindows at hw
  unfold insidePosition at hi
  have offset : i.pos + 118 = i.config.rightRecord := by omega
  have hcontains := List.contains_iff_mem.mpr hw
  simp only [badRead, hq, offset, true_and, ite_true, hb, hcontains, Bool.and_self] at h
  contradiction

private theorem local_record {i : Inside} {r : Inside ⊕ Exit}
    (hs : localStep i = some r) :
    i.rightRecord ≤ r.elim Inside.rightRecord Exit.rightRecord := by
  cases i with
  | mk passed right state record =>
    cases hr : rule state (right.headD false) with
    | none => simp only [localStep, hr, Bind.bind, Option.bind] at hs; contradiction
    | some action =>
      cases action with
      | mk write dir next =>
        cases dir <;> cases passed <;>
          simp only [localStep, hr, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hs
        all_goals subst r; simp [Nat.le_max_left]

private theorem scan_raw {fuel n : Nat} {i : Cursor} {r : Result}
    (hi : insidePosition i) (hrecord : 118 ≤ i.config.rightRecord)
    (hs : scan125 fuel i = some (n, false, r))
    (cut : Int) (l : List Bool) :
    safePrefix n (place cut l i.config) ∧ rawConclusion i cut l n r := by
  induction fuel generalizing i n r with
  | zero => simp [scan125] at hs
  | succ fuel ih =>
    have heq := cursorStep_eq i hi
    cases ht : cursorStep i with
    | none =>
      have localEq : localStep i.config = none := by simpa [ht] using heq.symm
      simp [scan125, ht] at hs
      obtain ⟨rfl, hsafe, rfl⟩ := hs
      refine ⟨?_, by simp [rawConclusion, run, step_frame, localEq]⟩
      intro t ht d hr
      have : t = 0 := by omega
      subst t
      have hd : d = place cut l i.config := by simpa [run, eq_comm] using hr
      subst d
      exact scan_head_safe hi hsafe cut l
    | some result =>
      cases result with
      | inr e =>
        have localEq : localStep i.config = some (.inr e) := by
          simpa [ht, strip] using heq.symm
        simp [scan125, ht] at hs
        obtain ⟨rfl, hsafe, rfl⟩ := hs
        have exitRun : run 1 (place cut l i.config) = some (returnAt cut l e) := by
          simp [run, step_frame, localEq]
        refine ⟨?_, exitRun⟩
        intro t ht d hr
        have cases_t : t = 0 ∨ t = 1 := by omega
        rcases cases_t with rfl | rfl
        · have hd : d = place cut l i.config := by simpa [run, eq_comm] using hr
          subst d
          exact scan_head_safe hi hsafe cut l
        · rw [exitRun] at hr
          cases hr
          intro bad
          have hp := bad.2.1
          change cut - 1 = cut + (e.rightRecord : Int) - 118 at hp
          have hrec : 118 ≤ e.rightRecord := Nat.le_trans hrecord (local_record localEq)
          omega
      | inl j =>
        have localEq : localStep i.config = some (.inl j.config) := by
          simpa [ht, strip] using heq.symm
        have jvalid := cursorStep_valid hi ht
        cases hj : scan125 fuel j with
        | none => simp [scan125, ht, hj] at hs
        | some v =>
          rcases v with ⟨k, bad, res⟩
          simp [scan125, ht, hj] at hs
          obtain ⟨rfl, ⟨hsafe, rfl⟩, rfl⟩ := hs
          have hrec : 118 ≤ j.config.rightRecord := Nat.le_trans hrecord (local_record localEq)
          obtain ⟨indSafe, indRun⟩ := ih jvalid hrec hj
          constructor
          · intro t ht' d hr
            cases t with
            | zero =>
              have hd : d = place cut l i.config := by simpa [run, eq_comm] using hr
              subst d
              exact scan_head_safe hi hsafe cut l
            | succ t =>
              exact indSafe t (by omega) d (by simpa [run, step_frame, localEq] using hr)
          · cases res <;> simpa [rawConclusion, run, step_frame, localEq] using indRun

private theorem return_outside {e : Exit} (hrec : 124 ≤ e.rightRecord)
    (hw : output e ∈ windows)
    (cut : Int) (l : List Bool) : outside125 (returnAt cut l e) := by
  constructor
  · change cut - 1 < cut + (e.rightRecord : Int) - 124
    omega
  · change (l.headD false :: e.suffix).drop
      (cut + (e.rightRecord : Int) - 124 - (cut - 1)).toNat ∈ windows
    have hdrop : (cut + (e.rightRecord : Int) - 124 - (cut - 1)).toNat =
        e.rightRecord - 124 + 1 := by omega
    rwa [hdrop, List.drop_succ_cons]

/-- Arbitration between the next exterior step and one complete excursion
    covers every defined prefix, even when the prefix ends inside the visit. -/
theorem no_forbidden_from_outside {n : Nat} {c d : Config}
    (hc : outside125 c) (hr : run n c = some d) : ¬ forbiddenRead d := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    cases n with
    | zero =>
      have he : d = c := by simpa [run, eq_comm] using hr
      subst d
      exact outside_safe hc
    | succ n =>
      rw [run, Option.bind_eq_some_iff] at hr
      obtain ⟨middle, hm, hn⟩ := hr
      rcases outside_step hc hm with hstay | hentry
      · exact ih n (by omega) hstay hn
      · obtain ⟨w, q, l, hw, hq, hmiddle⟩ := hentry
        obtain ⟨k, result, hscan, hclosed⟩ := checked_edge hw hq
        obtain ⟨hsafe, hraw⟩ :=
          scan_raw (by rfl) (show 118 ≤ (124 : Nat) by decide) hscan (outerCut c) l
        rw [← hmiddle] at hsafe
        by_cases hwithin : n ≤ k
        · exact hsafe n hwithin d hn
        cases result with
        | stopped i =>
          change run k (place (outerCut c) l (input w q).config) = some _ ∧ _ at hraw
          rw [← hmiddle] at hraw
          have hle := Wide.halt_is_first hraw.1 hraw.2 hn
          omega
        | finish e =>
          change run k (place (outerCut c) l (input w q).config) = some
            (returnAt (outerCut c) l e) at hraw
          rw [← hmiddle] at hraw
          have remain : run (n - k) (returnAt (outerCut c) l e) = some d := by
            have he : n = k + (n - k) := by omega
            rwa [he, run_add, hraw, Option.bind_some] at hn
          exact ih (n-k) (by omega)
            (return_outside hclosed.1 hclosed.2 (outerCut c) l) remain

theorem PublishedAnchorBridge :
    LateAnchor.tape4059.drop 4078 = unpack 125 anchorWord := by
  unfold LateAnchor.tape4059 LateAnchor.f4059 AnchorTrips.boundary
  rw [← List.map_drop, List.range_eq_range', List.drop_range']
  decide +kernel

theorem anchor_outside : outside125 LateAnchor.anchor4059 := by
  refine ⟨by decide, ?_⟩
  change LateAnchor.tape4059.drop 4078 ∈ windows
  rw [PublishedAnchorBridge]
  exact anchor_is_in_closed_set

/-- At every defined blank-run time at or after trip 4059's entrance,
    the physical F1 read at R - 118 avoids the eleven listed words. -/
theorem blank_no_forbidden_F1 {n : Nat} {d : Config}
    (hLate : 9224817 ≤ n) (h : run n Wide.blankForSeed = some d) :
    ¬ forbiddenRead d := by
  have ht : n = 9224817 + (n - 9224817) := by omega
  rw [ht, run_add, LateAnchor.blank_run_exact, Option.bind_some] at h
  exact no_forbidden_from_outside anchor_outside h

/-- At the monitored coordinate the raw right list consists of exactly
    the 119 recorded cells, in increasing coordinate order. -/
theorem blank_F1_word_excluded {n : Nat} {d : Config}
    (hLate : 9224817 ≤ n) (h : run n Wide.blankForSeed = some d)
    (state : d.state = .f) (head : d.head = d.rightRecord - 118)
    (bit : d.right.headD false = true) : d.right ∉ badWindows := by
  have hlen := (Wide.shape_on_blank h).2.2 (by omega)
  have width : d.right.length = 119 := by omega
  intro belongs
  exact blank_no_forbidden_F1 hLate h
    ⟨state, head, bit, by simpa [List.take_of_length_le (by omega : 119 ≥ d.right.length)] using belongs⟩

#print axioms PublishedAnchorBridge
#print axioms blank_no_forbidden_F1
#print axioms blank_F1_word_excluded

end Holdout696.RightWindow125
