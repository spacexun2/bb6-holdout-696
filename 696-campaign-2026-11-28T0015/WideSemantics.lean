import WideCertificate

namespace Holdout696.Wide

def atEntry (q : State) (w : List Bool) (cut : Int) (l : List Bool) : Config :=
  place cut (if q = .a then true :: l else l) (physicalInside q w)

def settledLeft (q : State) (w l : List Bool) : List Bool :=
  if q = .a then (!w.headD false) :: l else l

theorem guardedPreamble (cut : Int) (l tail : List Bool) :
    run 2 (atEntry .a (true :: tail) cut l) =
      some (place cut (false :: l) (physicalInside .d (true :: tail))) ∧
    avoids (cut+19) 2 (atEntry .a (true :: tail) cut l) := by
  constructor
  · simp [atEntry, physicalInside, place, run, step, rule]
    congr 1 <;> omega
  · simp [atEntry, physicalInside, place, avoids, atCutF, step, rule]
    all_goals omega

theorem normalizedArrival (q : State) (w : List Bool) (cut : Int) (l : List Bool) :
    ∃ n, run n (atEntry q w cut l) =
      some (place cut (settledLeft q w l) (model q w).config) ∧
      avoids (cut+19) n (atEntry q w cut l) := by
  by_cases hq : q = .a
  · subst q
    cases w with
    | nil =>
      refine ⟨0, ?_, ?_⟩
      · simp [run, atEntry, physicalInside, settledLeft, model, effective]
      · simp [avoids, atCutF, atEntry, physicalInside, place]
    | cons b tail =>
      cases b
      · refine ⟨0, ?_, ?_⟩
        · simp [run, atEntry, physicalInside, settledLeft, model, effective]
        · simp [avoids, atCutF, atEntry, physicalInside, place]
      · obtain ⟨hr, ha⟩ := guardedPreamble cut l tail
        exact ⟨2, by simpa [settledLeft, model, effective] using hr, ha⟩
  · refine ⟨0, ?_, ?_⟩
    · simp [run, atEntry, physicalInside, settledLeft, model, effective, hq]
    · simp [avoids, atCutF, atEntry, physicalInside, place]
      omega

theorem avoids_compose {inner : Int} {a b : Nat} {c middle : Config}
    (before : avoids inner a c) (hr : run a c = some middle)
    (after : avoids inner b middle) : avoids inner (a+b) c := by
  induction a generalizing c with
  | zero =>
    have he : c = middle := by simpa [run] using hr
    simpa [he] using after
  | succ a ih =>
    rw [Nat.succ_add]
    refine ⟨before.1, ?_⟩
    intro c' ht
    exact ih (before.2 c' ht) (by simpa [run, ht] using hr)

theorem get_go {t : Table} {i j g : Nat} {q : State}
    (checked : edgeCorrect t i q (.go j g)) :
    ∃ n e, scan 500 (model q (word t i)) = some (n, false, .finish e) ∧
      e.suffix.drop (e.rightRecord-118) = word t j ∧
      e.rightRecord = 118+g ∧ e.suffix.length = 119+g := by
  have h := checked.2.2
  unfold result at h
  cases hs : scan 500 (model q (word t i)) with
  | none => simp [hs] at h
  | some val =>
    rcases val with ⟨n, seen, what⟩
    cases seen <;> cases what <;> simp [hs] at h
    rename_i e
    exact ⟨n, e, rfl, h.1, h.2.1, h.2.2⟩

theorem get_fail {t : Table} {i n off : Nat} {q : State}
    (checked : edgeCorrect t i q (.fail n off)) :
    ∃ s, scan 500 (model q (word t i)) = some (n, false, .stopped s) ∧ s.passed.length = off := by
  have h := checked.2
  unfold result at h
  cases hs : scan 500 (model q (word t i)) with
  | none => simp [hs] at h
  | some val =>
    rcases val with ⟨k, seen, what⟩
    cases seen <;> cases what <;> simp [hs] at h
    rename_i s
    rcases h with ⟨hn, hpos⟩
    subst n
    exact ⟨s, rfl, hpos⟩

theorem raw_go {t : Table} {i j g : Nat} {q : State}
    (checked : edgeCorrect t i q (.go j g)) (cut : Int) (l : List Bool) :
    ∃ n e, avoids (cut+19) n (atEntry q (word t i) cut l) ∧
      run n (atEntry q (word t i) cut l) = some (returnAt cut (settledLeft q (word t i) l) e) ∧
      e.suffix.drop g = word t j ∧ e.rightRecord = 118+g ∧ e.suffix.length = 119+g := by
  obtain ⟨k, e, hs, hw, hrec, hlen⟩ := get_go checked
  obtain ⟨n, hp, havoid⟩ := normalizedArrival q (word t i) cut l
  have hh : insidePosition (model q (word t i)) := rfl
  have h0 := scan_frame hh hs cut (settledLeft q (word t i) l)
  have h1 := scan_avoids hh hs cut (settledLeft q (word t i) l)
  have hdrop : e.rightRecord - 118 = g := by omega
  exact ⟨n+k, e, avoids_compose havoid hp h1, by simpa [run_add, hp, rawConclusion] using h0,
    by simpa only [hdrop] using hw, hrec, hlen⟩

theorem raw_fail {t : Table} {i n off : Nat} {q : State}
    (checked : edgeCorrect t i q (.fail n off)) (cut : Int) (l : List Bool) :
    ∃ k c, avoids (cut+19) k (atEntry q (word t i) cut l) ∧
      run k (atEntry q (word t i) cut l) = some c ∧
      c.head = cut + off ∧ c.head < cut + 13 ∧ step c = none := by
  obtain ⟨s, hs, hp⟩ := get_fail checked
  obtain ⟨k, hn, havoid⟩ := normalizedArrival q (word t i) cut l
  let x := place cut (settledLeft q (word t i) l) s
  have hh : insidePosition (model q (word t i)) := rfl
  have h0 := scan_frame hh hs cut (settledLeft q (word t i) l)
  have h1 := scan_avoids hh hs cut (settledLeft q (word t i) l)
  change run n _ = some x ∧ step x = none at h0
  have hx : x.head = cut + off := by simp [x, place, hp]
  have hoff := checked.1
  exact ⟨k+n, x, avoids_compose havoid hn h1, by simpa [run_add, hn] using h0.1, hx, by omega, h0.2⟩

#print axioms raw_go
#print axioms raw_fail

end Holdout696.Wide

