import WideBandBatch0
import WideBandBatch1
import WideBandBatch2
import WideBandBatch3

namespace Holdout696.PairedClocks

private theorem allBatches96 (i : Nat) (hi : i < 37) : batch96 i = true := by
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verifiedBatch0
  · exact verifiedBatch1
  · exact verifiedBatch2
  · exact verifiedBatch3
  · exact verifiedBatch4
  · exact verifiedBatch5
  · exact verifiedBatch6
  · exact verifiedBatch7
  · exact verifiedBatch8
  · exact verifiedBatch9
  · exact verifiedBatch10
  · exact verifiedBatch11
  · exact verifiedBatch12
  · exact verifiedBatch13
  · exact verifiedBatch14
  · exact verifiedBatch15
  · exact verifiedBatch16
  · exact verifiedBatch17
  · exact verifiedBatch18
  · exact verifiedBatch19
  · exact verifiedBatch20
  · exact verifiedBatch21
  · exact verifiedBatch22
  · exact verifiedBatch23
  · exact verifiedBatch24
  · exact verifiedBatch25
  · exact verifiedBatch26
  · exact verifiedBatch27
  · exact verifiedBatch28
  · exact verifiedBatch29
  · exact verifiedBatch30
  · exact verifiedBatch31
  · exact verifiedBatch32
  · exact verifiedBatch33
  · exact verifiedBatch34
  · exact verifiedBatch35
  · exact verifiedBatch36

theorem everyRow96 (i : Nat) (hi : i < 1036) : rowOk96 i := by
  have q : i/28 < 37 := by omega
  have r : i%28 ∈ List.range 28 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (allBatches96 (i/28) q) _ r
  have ix : 28*(i/28)+i%28=i := by omega
  dsimp only at h
  simpa [ix,hi] using h

def bandPathEdge (i j : Nat) : Prop := j = (row96 i).main ∨ (row96 i).fringe = some j

theorem edge96 (i j : Nat) (hi : i < 1036) (step : bandPathEdge i j) :
    j < 1036 ∧ (row96 j).rank ≤ (row96 i).rank-1 := by
  have correct := everyRow96 i hi
  rcases step with rfl | fr
  · exact ⟨correct.2.2.2.2.1.1,correct.2.2.2.2.1.2.2⟩
  · have g := correct.2.2.2.2.2.1
    unfold goodFringe at g
    rw [fr] at g
    cases hm : fringe96 (key96 i) with
    | none => simp [hm] at g
    | some target =>
      rw [hm] at g
      exact ⟨g.1,g.2.2⟩

theorem primaryCovered96 (i : Nat) (hi : i < 1036) :
    goodArc i (row96 i).main (primary96 (key96 i)) := (everyRow96 i hi).2.2.2.2.1

theorem fringeCovered96 (i : Nat) (hi : i < 1036) : goodFringe i :=
  (everyRow96 i hi).2.2.2.2.2.1

inductive BandPath : Nat → Nat → Nat → Prop
  | nil (i : Nat) : BandPath 0 i i
  | next {n i j k : Nat} : BandPath n i j → bandPathEdge j k → BandPath (n+1) i k

theorem bound96 {n i j : Nat} (path : BandPath n i j) (hi : i < 1036) :
    j < 1036 ∧ (row96 j).rank ≤ (row96 i).rank-n := by
  induction path with
  | nil => exact ⟨hi, by simp⟩
  | next _ e ih =>
    rcases ih hi with ⟨hj, hjrank⟩
    rcases edge96 _ _ hj e with ⟨hk, hkrank⟩
    exact ⟨hk, by omega⟩

theorem rankOfSeed96 : (row96 0).rank = 955 := by decide +kernel

theorem orientationFromSeed96 {n j : Nat} (path : BandPath n 0 j) :
    oriented96 (row96 j).phase (row96 j).mask = true :=
  (everyRow96 j (bound96 path (by decide)).1).2.2.2.1

theorem activePrefixAfterRank96 {n j : Nat} (path : BandPath n 0 j) (enough : 955 ≤ n)
    (active : firstPair96 (row96 j).mask = none) :
    (row96 j).mask % (2^95) = band96ActiveMasks.getD ((row96 j).phase-5) 0 := by
  rcases bound96 path (by decide) with ⟨hj, h⟩
  rw [rankOfSeed96] at h
  exact (everyRow96 _ hj).2.2.2.2.2.2 (by omega) active

/-- Hole bits of the two cells ceded to the farther-left tape on a growth
    phase, with the farther-left bit first in physical order. -/
def releasePacket96 (phase m : Nat) : Nat := (Holdout696.Wide.updateExterior phase m >>> 96) % 4

private theorem splitAt95 {m p : Nat} (bound : m < 2^96) (known : m % (2^95) = p) :
    m = p ∨ m = p+2^95 := by
  change m < 0x1000000000000000000000000 at bound
  change m % 0x800000000000000000000000 = p at known
  change m = p ∨ m = p+0x800000000000000000000000
  have hd := Nat.mod_add_div m 0x800000000000000000000000
  have q : m / 0x800000000000000000000000 = 0 ∨
      m / 0x800000000000000000000000 = 1 := by omega
  rcases q with zero | one
  · rw [known,zero] at hd
    exact Or.inl (by omega)
  · rw [known,one] at hd
    exact Or.inr (by omega)

theorem phaseSixPacket {n j : Nat} (path : BandPath n 0 j) (enough : 955 ≤ n)
    (active : firstPair96 (row96 j).mask = none) (phase : (row96 j).phase = 6) :
    releasePacket96 6 (row96 j).mask = 0 ∨ releasePacket96 6 (row96 j).mask = 2 := by
  have m := activePrefixAfterRank96 path enough active
  rw [phase] at m
  change (row96 j).mask % (2^95) = 0x804020400080009248000 at m
  have bound := (everyRow96 j (bound96 path (by decide)).1).2.2.1
  rcases splitAt95 bound m with base | extra
  · rw [base]
    decide +kernel
  · rw [extra]
    decide +kernel

def settled18 (i : Nat) : Bool := (row96 i).rank == 0 && (row96 i).phase == 18

set_option maxRecDepth 37000 in
set_option maxHeartbeats 0 in
private theorem indexOfSettled18 : (List.range 1036).filter settled18 = [1033] := by
  decide +kernel

theorem settledEighteen_at_index {n j : Nat} (path : BandPath n 0 j) (enough : 955 ≤ n)
    (phase : (row96 j).phase = 18) : j = 1033 := by
  rcases bound96 path (by decide) with ⟨hj,h⟩
  rw [rankOfSeed96] at h
  have hz : (row96 j).rank = 0 := by omega
  have valid : j ∈ (List.range 1036).filter settled18 := by
    simp [settled18,hj,hz,phase]
  rw [indexOfSettled18] at valid
  simpa using valid

theorem phaseEighteenPacket {n j : Nat} (path : BandPath n 0 j) (enough : 955 ≤ n)
    (phase : (row96 j).phase = 18) : releasePacket96 18 (row96 j).mask = 0 := by
  rw [settledEighteen_at_index path enough phase]
  decide +kernel

#print axioms orientationFromSeed96
#print axioms primaryCovered96
#print axioms fringeCovered96
#print axioms activePrefixAfterRank96
#print axioms phaseSixPacket
#print axioms phaseEighteenPacket

end Holdout696.PairedClocks
