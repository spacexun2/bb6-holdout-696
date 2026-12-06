import TripTransducer

namespace Holdout696.TripTransducer

/-- A finite right string explicitly padded with two blanks ends its
    forward parse either in the delimiter or at an undefined F0. -/
def Parses (w : List Bool) : Prop :=
  ∃ a : List Atom, ∃ tail : List Bool,
    w = inTape a ++ false :: tail ∨ w = inTape a ++ true :: false :: false :: tail

theorem prepend_atom (x : Atom) {w : List Bool} (p : Parses w) :
    Parses (input x ++ w) := by
  obtain ⟨as, t, h|h⟩ := p
  · exact ⟨x::as,t,Or.inl (by simp [inTape, h, List.append_assoc])⟩
  · exact ⟨x::as,t,Or.inr (by simp [inTape, h, List.append_assoc])⟩

theorem split_ones (w : List Bool) :
    (∃ n, w = List.replicate n true) ∨
      ∃ n r, w = List.replicate n true ++ false :: r := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    cases b
    · exact Or.inr ⟨0,w,rfl⟩
    · rcases ih with ⟨n, hn⟩ | ⟨n, t, hn⟩
      · exact Or.inl ⟨n+1, by rw [hn,List.replicate_succ]⟩
      · exact Or.inr ⟨n+1,t, by rw [hn,List.replicate_succ,List.cons_append]⟩

theorem parses_with_blanks (w : List Bool) : Parses (w ++ [false,false]) := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind size ih =>
    have recur : ∀ u : List Bool, u.length < w.length → Parses (u ++ [false,false]) := by
      intro u hu
      exact ih u.length (by omega) u rfl
    cases w with
    | nil => exact ⟨[], [false], Or.inl rfl⟩
    | cons head tail =>
      cases head
      · exact ⟨[],tail++[false,false],Or.inl rfl⟩
      · cases tail with
        | nil => exact ⟨[],[],Or.inr rfl⟩
        | cons second rest =>
          cases second
          · cases rest with
            | nil => exact ⟨[],[false],Or.inr rfl⟩
            | cons third rest =>
              cases third
              · exact ⟨[],rest++[false,false],Or.inr rfl⟩
              · have small : rest.length < (true::false::true::rest).length := by simp; omega
                have h := prepend_atom .token (recur rest small)
                simpa [input, List.append_assoc] using h
          · rcases split_ones rest with ⟨k, hk⟩ | ⟨k, t, hk⟩
            · have h := prepend_atom (.ordinary k) (show Parses [false] from ⟨[],[],Or.inl rfl⟩)
              simpa [input, hk, List.append_assoc, List.cons_append] using h
            · have small : t.length < (true::true::rest).length := by simp [hk]; omega
              have h := prepend_atom (.ordinary k) (recur t small)
              simpa [input, hk, List.append_assoc, List.cons_append] using h

theorem fresh_run_stops_or_returns (w l : List Bool) (h r : Int) :
    let start := atHead .a h r l (false :: (w ++ [false,false]))
    (∃ n next, run n start = some next ∧ next.state = .a ∧ next.head = h-1) ∨
    (∃ n stop, run n start = some stop ∧ stop.state = .f ∧
      stop.right.headD false = false ∧ step stop = none) := by
  obtain ⟨atoms, t, hw|hw⟩ := parses_with_blanks w
  · dsimp
    rw [hw]
    refine Or.inl ⟨tripCost atoms, _, run_trip atoms l t h r, rfl, rfl⟩
  · dsimp
    rw [hw]
    obtain ⟨stop, hs, hf, _, ht⟩ := read_f_after_atoms atoms l (false::t) h r
    exact Or.inr ⟨_,stop,hs,hf,by simp [ht],by simp [step,hf,ht,rule]⟩

#print axioms parses_with_blanks
#print axioms fresh_run_stops_or_returns

end Holdout696.TripTransducer

