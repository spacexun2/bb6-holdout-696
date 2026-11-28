import BoundaryFeed
import BoundaryGuardData

namespace Holdout696.Wide

def nineHoles (v : Nat) : List Nat :=
  ((List.range 9).filter v.testBit).map (·+1)

def gapsOriented : List Nat → Bool
  | a :: b :: more => (b-a)%3 != 2 && gapsOriented (b :: more)
  | _ => true

def orientedBand (s : Nat × Nat) : Bool :=
  let first := (nextZero (selected121 s.1) 0).getD 121
  gapsOriented (0 :: (nineHoles s.2).map (·+first))

def possiblePredecessor (u : Nat) : List Nat → Bool
  | [] => u+4 > 10
  | d :: ds => if d+1 = u+3 then possiblePredecessor (d+1) ds else d+1 == u+4

def bandExport (v : Nat) : Bool := possiblePredecessor 0 (nineHoles v)

def firstShallow (v : Nat) : Option Nat :=
  (((List.range 8).reverse).find? (fun j => v.testBit j && v.testBit (j+1))).map (·+2)

def shallowExterior (v d : Nat) : Nat :=
  let high := (v >>> (d-1)) <<< (d-1)
  Nat.xor (Nat.xor v (3 <<< (d-2))) (high <<< 3) % 512

def bandTargets (s : Nat × Nat) : List (Nat × Nat) :=
  let (i,v) := s
  let outside := if v.testBit 8 then [(i,Nat.xor v 256)] else []
  let visit := match firstShallow v with
    | some d => (i, shallowExterior v d)
    | none => (recurrentNext i, updateExterior i v % 512)
  visit :: outside

def rowSafe (s : Nat × Nat) : Prop :=
  5 ≤ s.1 ∧ s.1 < 19 ∧ s.2 < 512 ∧ orientedBand s = true ∧
    (s.1 = 12 → firstShallow s.2 = none → bandExport s.2 = false) ∧
    (bandTargets s).all exteriorStates.contains = true

instance (s : Nat × Nat) : Decidable (rowSafe s) := by unfold rowSafe; infer_instance

theorem recurrentBandSeed : (5,2) ∈ exteriorStates := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem recurrentBandTable : exteriorStates.all (fun row => decide (rowSafe row)) = true := by
  decide +kernel

theorem recurrentBandLength : exteriorStates.length = 60 := by decide +kernel

theorem bandSafe {s : Nat × Nat} (hs : s ∈ exteriorStates) : rowSafe s := by
  exact of_decide_eq_true (List.all_eq_true.mp recurrentBandTable s hs)

def bandStep (s t : Nat × Nat) : Prop := t = s ∨ t ∈ bandTargets s

inductive BandReachable : Nat × Nat → Prop
  | seed : BandReachable (5,2)
  | step {s t} : BandReachable s → bandStep s t → BandReachable t

theorem reachableBandSafe {s : Nat × Nat} (h : BandReachable s) : s ∈ exteriorStates := by
  induction h with
  | seed => exact recurrentBandSeed
  | step _ move ih =>
    rcases move with rfl | listed
    · exact ih
    · have allCovered := (bandSafe ih).2.2.2.2.2
      exact List.contains_iff_mem.mp (List.all_eq_true.mp allCovered _ listed)

theorem noRecurrentExport {v : Nat} (h : BandReachable (12,v)) (hq : firstShallow v = none) :
    bandExport v = false := (bandSafe (reachableBandSafe h)).2.2.2.2.1 rfl hq

def hasPackedWall (u : Nat) : List Nat → Bool
  | [] => false
  | d :: ds => if d = u+3 then hasPackedWall d ds else d == u+4

theorem possiblePredecessor_covers_hidden (seen hidden : List Nat) (u : Nat)
    (hhidden : ∀ d ∈ hidden, 10 < d)
    (hwall : hasPackedWall u (seen.map (·+1) ++ hidden) = true) :
    possiblePredecessor u seen = true := by
  induction seen generalizing u with
  | nil =>
    cases hidden with
    | nil => simp [hasPackedWall] at hwall
    | cons d rest =>
      have bound := hhidden d (by simp)
      simp only [List.map_nil, List.nil_append, hasPackedWall] at hwall
      by_cases h3 : d = u+3
      · simpa [possiblePredecessor] using (show u+4 > 10 by omega)
      · have h4 : d = u+4 := by simpa [h3] using hwall
        simpa [possiblePredecessor] using (show u+4 > 10 by omega)
  | cons d ds ih =>
    change (if d+1 = u+3 then hasPackedWall (d+1) (ds.map (·+1) ++ hidden)
      else (d+1 == u+4)) = true at hwall
    change (if d+1 = u+3 then possiblePredecessor (d+1) ds else (d+1 == u+4)) = true
    by_cases h3 : d+1 = u+3
    · rw [ite_eq_left h3] at hwall ⊢
      exact ih (d+1) hwall
    · rwa [ite_eq_right h3] at hwall ⊢

theorem noRecurrentWallWithHiddenTail {v : Nat} {hidden : List Nat}
    (h : BandReachable (12,v)) (hq : firstShallow v = none)
    (hhidden : ∀ d ∈ hidden, 10 < d) :
    hasPackedWall 0 ((nineHoles v).map (·+1) ++ hidden) = false := by
  cases hv : hasPackedWall 0 ((nineHoles v).map (·+1) ++ hidden) with
  | false => rfl
  | true =>
    have hpossible : bandExport v = true :=
      possiblePredecessor_covers_hidden (nineHoles v) hidden 0 hhidden hv
    have hsafe := noRecurrentExport h hq
    simp [hpossible] at hsafe

#print axioms recurrentBandTable
#print axioms reachableBandSafe
#print axioms noRecurrentExport
#print axioms noRecurrentWallWithHiddenTail

end Holdout696.Wide
