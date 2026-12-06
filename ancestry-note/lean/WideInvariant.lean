import WideSemantics

namespace Holdout696.Wide

def windowCut (c : Config) : Int := c.rightRecord - 118
def suffixAtCut (c : Config) : List Bool := c.right.drop (windowCut c - c.head).toNat

def outside (t : Table) (i : Nat) (c : Config) : Prop :=
  c.head < windowCut c ∧ suffixAtCut c = word t i

def admissible (q : State) : Prop := q = .a ∨ q = .b ∨ q = .d ∨ q = .f

theorem edge_of_row {t : Table} {i : Nat} {q : State}
    (h : rowCorrect t i) (hq : admissible q) : edgeCorrect t i q (edge t q i) := by
  rcases hq with rfl | rfl | rfl | rfl
  · exact guards_a h
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

theorem drop_tail (r : List Bool) (n : Nat) : r.tail.drop n = r.drop (n+1) := by
  cases r <;> simp

theorem step_exterior {t : Table} {i : Nat} {c c' : Config}
    (hc : outside t i c) (hstep : step c = some c') :
    c'.rightRecord = c.rightRecord ∧
      (outside t i c' ∨ ∃ q l, admissible q ∧
        c' = atEntry q (word t i) (windowCut c) l) := by
  cases c with
  | mk l r q h rec =>
    obtain ⟨hlo, hr⟩ := hc
    change h < rec-118 at hlo
    change r.drop (rec-118-h).toNat = word t i at hr
    cases ha : rule q (r.headD false) with
    | none => simp only [step, ha, Bind.bind, Option.bind] at hstep; contradiction
    | some a =>
      cases a with
      | mk b dir q' =>
        cases dir with
        | left =>
          simp only [step, ha, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hstep
          subst c'
          refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
          · change h-1 < rec-118
            omega
          · change (l.headD false :: b :: r.tail).drop (rec-118-(h-1)).toNat = word t i
            have ha0 : (rec-118-(h-1)).toNat = (rec-118-h-1).toNat + 1 + 1 := by omega
            have ha1 : (rec-118-h-1).toNat + 1 = (rec-118-h).toNat := by omega
            rw [ha0, List.drop_succ_cons, List.drop_succ_cons, drop_tail, ha1]
            exact hr
        | right =>
          simp only [step, ha, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hstep
          subst c'
          have hmax : max rec (h+1) = rec := by omega
          have ha0 : (rec-118-(h+1)).toNat + 1 = (rec-118-h).toNat := by omega
          constructor
          · exact hmax
          · by_cases edgeHit : h+1 = rec-118
            · right
              have tailWord : r.tail = word t i := by
                rw [← hr, ← ha0, ← drop_tail]
                simp [edgeHit]
              have ht := right_entry_types ha (show Direction.right = .right by rfl)
              rcases ht with ⟨hq, hb⟩ | hq | hq | hq
              · change q' = .a at hq
                change b = true at hb
                subst q'
                subst b
                refine ⟨.a, l, Or.inl rfl, ?_⟩
                simp [atEntry, physicalInside, place, windowCut, edgeHit, tailWord]
                omega
              · change q' = .b at hq
                subst q'
                refine ⟨.b, b :: l, Or.inr (Or.inl rfl), ?_⟩
                simp [atEntry, physicalInside, place, windowCut, edgeHit, tailWord]
                omega
              · change q' = .d at hq
                subst q'
                refine ⟨.d, b :: l, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
                simp [atEntry, physicalInside, place, windowCut, edgeHit, tailWord]
                omega
              · change q' = .f at hq
                subst q'
                refine ⟨.f, b :: l, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
                simp [atEntry, physicalInside, place, windowCut, edgeHit, tailWord]
                omega
            · left
              refine ⟨?_, ?_⟩
              · change h+1 < max rec (h+1)-118
                rw [hmax]
                omega
              · change r.tail.drop (max rec (h+1)-118-(h+1)).toNat = word t i
                rw [hmax, drop_tail, ha0, hr]

theorem finish_outside {t : Table} {j g : Nat} {e : Exit} (cut : Int) (l : List Bool)
    (hh : e.rightRecord = 118+g) (hw : e.suffix.drop g = word t j) :
    outside t j (returnAt cut l e) := by
  constructor
  · unfold windowCut
    change cut-1 < cut+e.rightRecord-118
    omega
  · unfold suffixAtCut windowCut
    change (l.headD false::e.suffix).drop (cut+e.rightRecord-118-(cut-1)).toNat = word t j
    have hpos : (cut+e.rightRecord-118-(cut-1)).toNat = g+1 := by omega
    rw [hpos, List.drop_succ_cons, hw]

theorem step_record {c c' : Config} (h : step c = some c') :
    c.rightRecord ≤ c'.rightRecord := by
  cases c with
  | mk l r q head rec =>
    cases ha : rule q (r.headD false) with
    | none => simp only [step, ha, Bind.bind, Option.bind] at h; contradiction
    | some a =>
      cases a with
      | mk b dir q' =>
        cases dir <;>
          simp only [step, ha, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at h <;>
          subst c' <;> simp [Int.max_def] <;> omega

theorem run_record {c c' : Config} {n : Nat} (h : run n c = some c') :
    c.rightRecord ≤ c'.rightRecord := by
  induction n generalizing c with
  | zero =>
    have he : c = c' := by simpa [run] using h
    simp [he]
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨middle, hm, hn⟩ := h
    exact Int.le_trans (step_record hm) (ih hn)

theorem no_run_after_halt {c : Config} (h : step c = none) {n : Nat} (hn : 0 < n) :
    run n c = none := by
  cases n with
  | zero => omega
  | succ n => simp [run, h]

theorem halt_is_first {start stop next : Config} {n k : Nat}
    (h : run n start = some stop) (hs : step stop = none)
    (hk : run k start = some next) : k ≤ n := by
  by_cases hgood : k ≤ n
  · exact hgood
  · have he : k = n + (k-n) := by omega
    rw [he, run_add, h] at hk
    simp only [Option.bind_some] at hk
    rw [no_run_after_halt (n := k-n) hs (by omega)] at hk
    contradiction

/-- Repeated raw visits preserve the table when they return. Whenever a run
    actually halts, the halted head is strictly left of the last 106 cells. -/
theorem halt_left_of_right106 {t : Table}
    (cert : ∀ i : Nat, i < 510 → rowCorrect t i)
    {start stop : Config} {i n : Nat} (hi : i < 510) (hs : outside t i start)
    (hr : run n start = some stop) (hh : step stop = none) :
    stop.head < stop.rightRecord - 105 := by
  induction n using Nat.strongRecOn generalizing start stop i with
  | ind n ih =>
    cases n with
    | zero =>
      have eq : start = stop := by simpa [run] using hr
      subst stop
      have hlo := hs.1
      unfold windowCut at hlo
      omega
    | succ n =>
      rw [run, Option.bind_eq_some_iff] at hr
      obtain ⟨middle, hm, hn⟩ := hr
      obtain ⟨hrec, hstat | henter⟩ := step_exterior hs hm
      · exact ih n (by omega) hi hstat hn hh
      · obtain ⟨q, l, hq, hmid⟩ := henter
        have checked := edge_of_row (cert i hi) hq
        cases he : edge t q i with
        | fail length offset =>
          rw [he] at checked
          obtain ⟨k, target, _, runK, _, whereHalt, ht⟩ :=
            raw_fail checked (windowCut start) l
          rw [← hmid] at runK
          have e := Nat.le_antisymm (halt_is_first hn hh runK) (halt_is_first runK ht hn)
          rw [e, hn] at runK
          cases runK
          have hmono := run_record hn
          unfold windowCut at whereHalt
          omega
        | go j growth =>
          rw [he] at checked
          obtain ⟨k, e, _, runK, hw, high, _⟩ := raw_go checked (windowCut start) l
          rw [← hmid] at runK
          have nk : k ≤ n := halt_is_first hn hh runK
          have nsplit : n = k + (n - k) := by omega
          rw [nsplit, run_add, runK] at hn
          simp only [Option.bind_some] at hn
          exact ih (n-k) (by omega) checked.1 (finish_outside _ _ high hw) hn hh

theorem avoids_at_reached {inner : Int} {start stop : Config} {k n : Nat}
    (ha : avoids inner k start) (hr : run n start = some stop) (hk : n ≤ k) :
    ¬atCutF inner stop := by
  induction n generalizing start k with
  | zero =>
    have eq : start = stop := by simpa [run] using hr
    subst stop
    cases k with
    | zero => exact ha
    | succ k => exact ha.1
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [run, Option.bind_eq_some_iff] at hr
      obtain ⟨m, hs, ht⟩ := hr
      exact ih (ha.2 m hs) ht (by omega)

theorem excludes_growth_adjusted_f {start middle stop : Config} {k n : Nat}
    (hrec : middle.rightRecord = start.rightRecord)
    (ha : avoids (windowCut start+19) k middle)
    (hr : run n middle = some stop) (h : n ≤ k) :
    ¬(stop.head = stop.rightRecord-99 ∧ stop.state = .f) := by
  rintro ⟨p, q⟩
  have hmono := run_record hr
  have hloc : windowCut start + 19 - 19 ≤ stop.head := by
    unfold windowCut
    omega
  exact avoids_at_reached ha hr h ⟨Or.inr p, q, hloc⟩

/-- No finite continuation touches F at the rolling cut of the last 100 cells.
    The coordinate is computed from the reached configuration's own record. -/
theorem no_f_at_current100 {t : Table}
    (cert : ∀ i : Nat, i < 510 → rowCorrect t i)
    {start stop : Config} {i n : Nat} (hi : i < 510) (hs : outside t i start)
    (hr : run n start = some stop) :
    ¬(stop.head = stop.rightRecord-99 ∧ stop.state = .f) := by
  induction n using Nat.strongRecOn generalizing start stop i with
  | ind n ih =>
    cases n with
    | zero =>
      have eq : start = stop := by simpa [run] using hr
      subst stop
      have hlo := hs.1
      unfold windowCut at hlo
      rintro ⟨he, _⟩
      omega
    | succ n =>
      rw [run, Option.bind_eq_some_iff] at hr
      obtain ⟨middle, hm, hn⟩ := hr
      obtain ⟨hrec, hstat | hentry⟩ := step_exterior hs hm
      · exact ih n (by omega) hi hstat hn
      · obtain ⟨q, l, hq, em⟩ := hentry
        have checked := edge_of_row (cert i hi) hq
        cases he : edge t q i with
        | fail length offset =>
          rw [he] at checked
          obtain ⟨k, busted, ha, hk, _, _, broken⟩ := raw_fail checked (windowCut start) l
          rw [← em] at ha hk
          exact excludes_growth_adjusted_f hrec ha hn (halt_is_first hk broken hn)
        | go j growth =>
          rw [he] at checked
          obtain ⟨k, e, ha, hk, hw, high, _⟩ := raw_go checked (windowCut start) l
          rw [← em] at ha hk
          by_cases hnk : n ≤ k
          · exact excludes_growth_adjusted_f hrec ha hn hnk
          · have hsplit : n = k + (n-k) := by omega
            rw [hsplit, run_add, hk] at hn
            simp only [Option.bind_some] at hn
            exact ih (n-k) (by omega) checked.1 (finish_outside _ _ high hw) hn

#print axioms halt_left_of_right106
#print axioms no_f_at_current100

end Holdout696.Wide

