import ReturnSafety

namespace Holdout696.TripTransducer

def FirstTouch (start : Config) (target : Int) (q : State) (time : Nat) : Prop :=
  ∃ here, run time start = some here ∧ here.head = target ∧ here.state = q ∧
    ∀ earlier mid, earlier < time → run earlier start = some mid → mid.head < target

theorem run_head_upper {a b : Config} {n : Nat} (h : run n a = some b) :
    b.head ≤ a.head + n := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := by simpa [run] using h
    simp [eq]
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hb⟩ := h
    have H := ih hb
    rcases step_head_delta hm with d|d <;> omega

theorem ordinary_first_b (k : Nat) (l w : List Bool) (h r : Int) :
    FirstTouch (atHead .b h r l (input (.ordinary k) ++ w)) h .b 0 := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  omega

theorem ordinary_first_d (k : Nat) (l w : List Bool) (h r : Int) :
    FirstTouch (atHead .b h r l (input (.ordinary k) ++ w)) (h+1) .d 1 := by
  let reached := atHead .d (h+1) (max r (h+1)) (false::l)
    (true :: (List.replicate k true ++ [false] ++ w))
  refine ⟨reached, by simp [reached, input, atHead, run, step, rule, List.append_assoc],
    rfl,rfl,?_⟩
  intro t m ht hr
  have hb := run_head_upper hr
  change h + (t : Int) ≥ m.head at hb
  omega

theorem ordinary_first_two (k : Nat) (l w : List Bool) (h r : Int) :
    FirstTouch (atHead .b h r l (input (.ordinary k) ++ w)) (h+2) .a 2 := by
  let reached := atHead .a (h+2) (max (max r (h+1)) (h+1+1)) (true::false::l)
    (List.replicate k true ++ [false] ++ w)
  refine ⟨reached, ?_,rfl,rfl,?_⟩
  · simp [reached, input, atHead, run, step, rule, List.append_assoc]
    omega
  · intro t m ht hr
    have hb := run_head_upper hr
    change h + (t : Int) ≥ m.head at hb
    omega

/-- In an ordinary run of length k+2, the first touch at any cell from
    the third 1 through the terminal zero is in A. -/
theorem ordinary_first_a (k j : Nat) (hj : 2 ≤ j) (hu : j ≤ k+2)
    (l w : List Bool) (h r : Int) :
    FirstTouch (atHead .b h r l (input (.ordinary k) ++ w)) (h+j) .a (3*(j-2)+2) := by
  induction k generalizing j l h r with
  | zero =>
    have he : j=2 := by omega
    subst j
    simpa using ordinary_first_two 0 l w h r
  | succ k ih =>
    by_cases he : j=2
    · subst j
      simpa using ordinary_first_two (k+1) l w h r
    · have first3 := ordinary_one l w h r k
      obtain ⟨here, hhere, hp, hq, earlier⟩ :=
        ih (j-1) (by omega) (by omega) (false::l) (h+1) (max r (h+2))
      have hc : 3*(j-2)+2 = 3+(3*((j-1)-2)+2) := by omega
      refine ⟨here,?_,by omega,hq,?_⟩
      · rw [hc, run_add, first3]
        exact hhere
      · intro t m ht hm
        by_cases hh : t<3
        · have hbound := run_head_upper hm
          change h + (t : Int) ≥ m.head at hbound
          omega
        · have hs : t=3+(t-3) := by omega
          rw [hs,run_add,first3] at hm
          simp only [Option.bind_some] at hm
          have hbound := earlier (t-3) m (by omega) hm
          omega

#print axioms ordinary_first_a

end Holdout696.TripTransducer

