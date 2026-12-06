import ProducerGuard
import TripTransducer

namespace Holdout696.Ancestry

open TripTransducer

theorem read_append (q : Mode) (u v : List Bool) :
    readWord q (u ++ v) = (do
      let (next, a) ← readWord q u
      let (last, b) ← readWord next v
      pure (last, a ++ b)) := by
  induction u generalizing q with
  | nil =>
    cases h : readWord q v with
    | none => simp [readWord, h]
    | some p => cases p; simp [readWord, h]
  | cons x xs ih =>
    cases h : emit q x with
    | none => simp [readWord, h]
    | some pair =>
      rcases pair with ⟨next, first⟩
      simp only [List.cons_append, readWord, h, Bind.bind, Option.bind, Pure.pure]
      rw [ih]
      cases hmid : readWord next xs with
      | none => rfl
      | some result =>
        rcases result with ⟨last, more⟩
        cases hr : readWord last v with
        | none => simp [hr, Bind.bind, Option.bind, Pure.pure]
        | some result =>
          cases result
          simp [hr, Bind.bind, Option.bind, Pure.pure, List.append_assoc]

private theorem copy_word (w : List Bool) : readWord .copy w = some (.copy, w) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [readWord, emit, ih]

private theorem long_word (k : Nat) :
    readWord .long (List.replicate k true ++ [false]) =
      some (.boundary false, List.replicate k true ++ [false, true, true]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readWord, emit, ih]

private theorem read_fold (atoms : List Atom) (a : Bool) (tail : List Bool) :
    readWord (.boundary a) (inTape atoms ++ false :: tail) =
      some (.copy, (xor a (retBit (nextState atoms))) :: (paint atoms ++ true :: tail)) := by
  induction atoms generalizing a with
  | nil => cases a <;> simp [inTape, paint, readWord, emit, copy_word, nextState, retBit]
  | cons atom rest ih =>
    have hinput : inTape (atom :: rest) ++ false :: tail =
        input atom ++ (inTape rest ++ false :: tail) := by simp [inTape]
    rw [hinput, read_append]
    cases atom with
    | token =>
      have ht : readWord (.boundary a) (input .token) =
        some (.boundary true, [a, true, true]) := rfl
      cases a <;> simp [ht, Bind.bind, Option.bind, Pure.pure, ih,
        paint, output, nextState, retState, retBit]
    | ordinary k =>
      cases k with
      | zero =>
        have ht : readWord (.boundary a) (input (.ordinary 0)) =
          some (.boundary false, [!a, true, true]) := rfl
        cases a <;> simp [ht, Bind.bind, Option.bind, Pure.pure, ih,
          paint, output, nextState, retState, retBit]
      | succ k =>
        have hl : readWord (.boundary a) (input (.ordinary (k+1))) =
            some (.boundary false, a :: (List.replicate k true ++ [false,true,true])) := by
          simp [input, List.replicate_succ, readWord, emit, long_word]
        cases a <;> simp [hl, Bind.bind, Option.bind, Pure.pure, ih,
          paint, output, nextState, retState, retBit, List.append_assoc]

def returnedBody (atoms : List Atom) (tail : List Bool) : List Bool :=
  retBit (nextState atoms) :: (paint atoms ++ true :: tail)

theorem explicit_fold_map (atoms : List Atom) (tail : List Bool) :
    T (inTape atoms ++ false :: tail) = some (returnedBody atoms tail) := by
  simp [T, read_fold, flush, returnedBody]

/-- A successful trip written with a literal fold agrees with the streaming map.
    The recorded input and return words exclude their fresh head cells. -/
theorem raw_explicit_fold (atoms : List Atom) (tail : List Bool) (h r : Int) :
    ∃ c, run (tripCost atoms) (atHead .a h r [] (false :: (inTape atoms ++ false :: tail))) =
        some c ∧ c.head = h - 1 ∧ c.state = .a ∧
      T (inTape atoms ++ false :: tail) = some c.right.tail := by
  have hraw := run_trip atoms [] tail h r
  rw [pop_view] at hraw
  refine ⟨_, hraw, rfl, rfl, ?_⟩
  exact explicit_fold_map atoms tail

theorem raw_explicit_fold_preserves_G (atoms : List Atom) (tail : List Bool)
    (h r : Int) (guard : G (inTape atoms ++ false :: tail)) :
    ∃ c, run (tripCost atoms) (atHead .a h r [] (false :: (inTape atoms ++ false :: tail))) =
        some c ∧ G c.right.tail := by
  obtain ⟨c, run_c, _, _, stream⟩ := raw_explicit_fold atoms tail h r
  exact ⟨c, run_c, trip_preserves_G guard stream⟩

#print axioms raw_explicit_fold
#print axioms raw_explicit_fold_preserves_G

end Holdout696.Ancestry
