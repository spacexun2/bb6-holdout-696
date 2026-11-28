import WideBand96
import TapeEquiv

namespace Holdout696.PairedClocks

theorem rankZeroAfterMoves {n j : Nat} (path : BandPath n 0 j)
    (enough : 955 ≤ n) : (row96 j).rank = 0 := by
  have h := (bound96 path (by decide)).2
  rw [rankOfSeed96] at h
  omega

theorem rankZeroContinues {n i j : Nat} (path : BandPath n i j)
    (known : i < 1036) (settled : (row96 i).rank = 0) :
    j < 1036 ∧ (row96 j).rank = 0 := by
  rcases bound96 path known with ⟨range, h⟩
  exact ⟨range, by omega⟩

open Holdout696.TripTransducer

private theorem keyAppend (a b : List Bool) :
    cellsKey (a++b) = cellsKey a + 2^a.length * cellsKey b := by
  induction a with
  | nil => simp [cellsKey]
  | cons bit rest ih =>
    simp only [List.cons_append, cellsKey, ih, List.length_cons, Nat.pow_succ]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm]
    omega

theorem keyBound (a : List Bool) : cellsKey a < 2^a.length := by
  induction a with
  | nil => decide
  | cons b rest ih =>
    simp only [cellsKey,List.length_cons,Nat.pow_succ]
    cases b <;> simp [bitValue] <;> omega

private theorem sameSizePaint (a : Atom) (q : State) :
    (output q a).length = (input a).length := by
  cases a with
  | token => rfl
  | ordinary k => cases k <;> simp [output,input] <;> omega

theorem paintLength (atoms : List Atom) :
    (paint atoms).length = (inTape atoms).length := by
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
    change (output _ atom ++ paint rest).length = (input atom ++ inTape rest).length
    simp [sameSizePaint,ih]

/-- In a window beginning at or to the left of the B0 delimiter, deleting
    any equally long left prefix preserves the strict rise of its key.
    All cells to the right of the delimiter can be the same arbitrary list. -/
theorem delimiterRaisesCroppedKey (prior after farther : List Bool) (crop : Nat)
    (lengths : prior.length = after.length) (inRange : crop ≤ prior.length) :
    cellsKey ((prior ++ false :: farther).drop crop) <
      cellsKey ((after ++ true :: farther).drop crop) := by
  have inAfter : crop ≤ after.length := lengths ▸ inRange
  rw [List.drop_append_of_le_length inRange, List.drop_append_of_le_length inAfter]
  simp [keyAppend,List.length_drop,lengths,cellsKey,bitValue,Nat.mul_add]
  have h := keyBound (prior.drop crop)
  simp only [List.length_drop,lengths] at h
  omega

/-- Projection of a complete raw trip. The delimiter changes from 0 to 1
    and the physical right suffix `tail` is identical. -/
theorem rawDelimiterProgress (atoms : List Atom) (l tail : List Bool) (head record : Int)
    (crop : Nat) (range : crop ≤ (false :: inTape atoms).length) :
    let before := false :: inTape atoms
    let after := retBit (nextState atoms) :: paint atoms
    (run (tripCost atoms) (atHead .a head record l (before ++ false :: tail)) =
        some (leftInput .a (head-1) (max record (head+1+(inTape atoms).length))
          l (after ++ true :: tail))) ∧
    cellsKey ((before ++ false :: tail).drop crop) <
      cellsKey ((after ++ true :: tail).drop crop) := by
  dsimp
  constructor
  · simpa [pop_view] using run_trip atoms l tail head record
  · exact delimiterRaisesCroppedKey (false :: inTape atoms)
      (retBit (nextState atoms) :: paint atoms) tail crop (by simp [paintLength]) range

theorem eventuallyConstantOfBounded (value : Nat → Nat) (cap : Nat)
    (bounded : ∀ n, value n ≤ cap)
    (monotone : ∀ n, value n ≤ value (n+1)) :
    ∃ start, ∀ j, start ≤ j → value start = value j := by
  induction cap using Nat.strongRecOn with
  | ind cap ih =>
    by_cases reaches : ∃ n, value n = cap
    · obtain ⟨start,atCap⟩ := reaches
      have increasing {i j : Nat} (h : i ≤ j) : value i ≤ value j := by
        induction j with
        | zero => have z : i = 0 := by omega
                  simp [z]
        | succ j ih =>
          by_cases smaller : i ≤ j
          · exact Nat.le_trans (ih smaller) (monotone j)
          · have eq : i = j+1 := by omega
            simp [eq]
      exact ⟨start,fun j hj => Nat.le_antisymm (increasing hj) (by simpa [atCap] using bounded j)⟩
    · have unequal : value 0 ≠ cap := fun hn => reaches ⟨0,hn⟩
      have upper := bounded 0
      have pos : 0 < cap := by omega
      exact ih (cap-1) (by omega) (fun n => by
        have ne : value n ≠ cap := fun hn => reaches ⟨n,hn⟩
        have le := bounded n
        omega)

theorem noMoreExposedUpdates (value : Nat → Nat) (hit : Nat → Prop) (cap : Nat)
    (bounded : ∀ n, value n ≤ cap) (monotone : ∀ n, value n ≤ value (n+1))
    (strict : ∀ n, hit n → value n < value (n+1)) :
    ∃ start, ∀ j, start ≤ j → ¬ hit j := by
  obtain ⟨start, constant⟩ := eventuallyConstantOfBounded value cap bounded monotone
  refine ⟨start,?_⟩
  intro j later reached
  have a := constant j later
  have b := constant (j+1) (by omega)
  have c := strict j reached
  omega

#print axioms rankZeroAfterMoves
#print axioms rankZeroContinues
#print axioms rawDelimiterProgress
#print axioms eventuallyConstantOfBounded
#print axioms noMoreExposedUpdates

end Holdout696.PairedClocks
