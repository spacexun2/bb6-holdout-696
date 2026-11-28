import LateWindowData

namespace Holdout696.Wide

/-- Once there has been a zero, phase records the distance from it modulo 3. -/
def noTypeTwo : List Bool → Bool → Nat → Bool
  | [], _, _ => true
  | true :: rest, seen, phase => noTypeTwo rest seen ((phase+1)%3)
  | false :: rest, seen, phase =>
    (!seen || phase != 2) && noTypeTwo rest true 1

def stays (ids : List Nat) (admitHalt : Bool) (i : Nat) (q : State) : Bool :=
  match edge data q i with
  | .go j _ => ids.contains j
  | .fail _ _ => admitHalt

def lateOrdinaryRow (i : Nat) : Bool :=
  i < 510 &&
  noTypeTwo ((word data i).take 114) false 0 &&
  ((word data i).take 26).contains false &&
  stays laterOrdinary false i .a &&
  stays laterOrdinary false i .b &&
  stays laterOrdinary false i .d

def lateAllRow (i : Nat) : Bool :=
  i < 510 &&
  noTypeTwo ((word data i).take 17) false 0 &&
  stays laterAll true i .a &&
  stays laterAll true i .b &&
  stays laterAll true i .d &&
  stays laterAll true i .f

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_0 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (0+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_8 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (8+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_16 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (16+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_24 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (24+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_32 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (32+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_40 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (40+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_48 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (48+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_56 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (56+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_64 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (64+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_72 : ∀ i : Fin 8, lateOrdinaryRow (laterOrdinary.getD (72+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abd_80 : ∀ i : Fin 2, lateOrdinaryRow (laterOrdinary.getD (80+i.val) 510) = true := by
  decide +kernel

private theorem abd_rows (j : Nat) (hj : j < 82) : lateOrdinaryRow (laterOrdinary.getD j 510) = true := by
  by_cases h0 : j < 8
  · have he : 0+(j-0) = j := by omega
    simpa only [he] using abd_0 ⟨j-0, by omega⟩
  by_cases h8 : j < 16
  · have he : 8+(j-8) = j := by omega
    simpa only [he] using abd_8 ⟨j-8, by omega⟩
  by_cases h16 : j < 24
  · have he : 16+(j-16) = j := by omega
    simpa only [he] using abd_16 ⟨j-16, by omega⟩
  by_cases h24 : j < 32
  · have he : 24+(j-24) = j := by omega
    simpa only [he] using abd_24 ⟨j-24, by omega⟩
  by_cases h32 : j < 40
  · have he : 32+(j-32) = j := by omega
    simpa only [he] using abd_32 ⟨j-32, by omega⟩
  by_cases h40 : j < 48
  · have he : 40+(j-40) = j := by omega
    simpa only [he] using abd_40 ⟨j-40, by omega⟩
  by_cases h48 : j < 56
  · have he : 48+(j-48) = j := by omega
    simpa only [he] using abd_48 ⟨j-48, by omega⟩
  by_cases h56 : j < 64
  · have he : 56+(j-56) = j := by omega
    simpa only [he] using abd_56 ⟨j-56, by omega⟩
  by_cases h64 : j < 72
  · have he : 64+(j-64) = j := by omega
    simpa only [he] using abd_64 ⟨j-64, by omega⟩
  by_cases h72 : j < 80
  · have he : 72+(j-72) = j := by omega
    simpa only [he] using abd_72 ⟨j-72, by omega⟩
  have he : 80+(j-80) = j := by omega
  simpa only [he] using abd_80 ⟨j-80, by omega⟩
set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_0 : ∀ i : Fin 8, lateAllRow (laterAll.getD (0+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_8 : ∀ i : Fin 8, lateAllRow (laterAll.getD (8+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_16 : ∀ i : Fin 8, lateAllRow (laterAll.getD (16+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_24 : ∀ i : Fin 8, lateAllRow (laterAll.getD (24+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_32 : ∀ i : Fin 8, lateAllRow (laterAll.getD (32+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_40 : ∀ i : Fin 8, lateAllRow (laterAll.getD (40+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_48 : ∀ i : Fin 8, lateAllRow (laterAll.getD (48+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_56 : ∀ i : Fin 8, lateAllRow (laterAll.getD (56+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_64 : ∀ i : Fin 8, lateAllRow (laterAll.getD (64+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_72 : ∀ i : Fin 8, lateAllRow (laterAll.getD (72+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_80 : ∀ i : Fin 8, lateAllRow (laterAll.getD (80+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_88 : ∀ i : Fin 8, lateAllRow (laterAll.getD (88+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_96 : ∀ i : Fin 8, lateAllRow (laterAll.getD (96+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_104 : ∀ i : Fin 8, lateAllRow (laterAll.getD (104+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_112 : ∀ i : Fin 8, lateAllRow (laterAll.getD (112+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem abdf_120 : ∀ i : Fin 5, lateAllRow (laterAll.getD (120+i.val) 510) = true := by
  decide +kernel

private theorem abdf_rows (j : Nat) (hj : j < 125) : lateAllRow (laterAll.getD j 510) = true := by
  by_cases h0 : j < 8
  · have he : 0+(j-0) = j := by omega
    simpa only [he] using abdf_0 ⟨j-0, by omega⟩
  by_cases h8 : j < 16
  · have he : 8+(j-8) = j := by omega
    simpa only [he] using abdf_8 ⟨j-8, by omega⟩
  by_cases h16 : j < 24
  · have he : 16+(j-16) = j := by omega
    simpa only [he] using abdf_16 ⟨j-16, by omega⟩
  by_cases h24 : j < 32
  · have he : 24+(j-24) = j := by omega
    simpa only [he] using abdf_24 ⟨j-24, by omega⟩
  by_cases h32 : j < 40
  · have he : 32+(j-32) = j := by omega
    simpa only [he] using abdf_32 ⟨j-32, by omega⟩
  by_cases h40 : j < 48
  · have he : 40+(j-40) = j := by omega
    simpa only [he] using abdf_40 ⟨j-40, by omega⟩
  by_cases h48 : j < 56
  · have he : 48+(j-48) = j := by omega
    simpa only [he] using abdf_48 ⟨j-48, by omega⟩
  by_cases h56 : j < 64
  · have he : 56+(j-56) = j := by omega
    simpa only [he] using abdf_56 ⟨j-56, by omega⟩
  by_cases h64 : j < 72
  · have he : 64+(j-64) = j := by omega
    simpa only [he] using abdf_64 ⟨j-64, by omega⟩
  by_cases h72 : j < 80
  · have he : 72+(j-72) = j := by omega
    simpa only [he] using abdf_72 ⟨j-72, by omega⟩
  by_cases h80 : j < 88
  · have he : 80+(j-80) = j := by omega
    simpa only [he] using abdf_80 ⟨j-80, by omega⟩
  by_cases h88 : j < 96
  · have he : 88+(j-88) = j := by omega
    simpa only [he] using abdf_88 ⟨j-88, by omega⟩
  by_cases h96 : j < 104
  · have he : 96+(j-96) = j := by omega
    simpa only [he] using abdf_96 ⟨j-96, by omega⟩
  by_cases h104 : j < 112
  · have he : 104+(j-104) = j := by omega
    simpa only [he] using abdf_104 ⟨j-104, by omega⟩
  by_cases h112 : j < 120
  · have he : 112+(j-112) = j := by omega
    simpa only [he] using abdf_112 ⟨j-112, by omega⟩
  have he : 120+(j-120) = j := by omega
  simpa only [he] using abdf_120 ⟨j-120, by omega⟩

theorem late_ordinary_graph :
    laterIndex ∈ laterOrdinary ∧ laterOrdinary.length = 82 ∧ laterOrdinary.Nodup ∧
    laterOrdinary.all lateOrdinaryRow = true := by
  have fixed : laterIndex ∈ laterOrdinary ∧ laterOrdinary.length = 82 ∧ laterOrdinary.Nodup := by
    decide +kernel
  refine ⟨fixed.1, fixed.2.1, fixed.2.2, List.all_eq_true.mpr ?_⟩
  intro x hx
  obtain ⟨i, hi, hit⟩ := List.getElem_of_mem hx
  have hi' : i < 82 := by simpa only [fixed.2.1] using hi
  have checked := abd_rows i hi'
  simpa [List.getD, List.getElem?_eq_getElem hi, hit] using checked

theorem late_all_graph :
    laterIndex ∈ laterAll ∧ laterAll.length = 125 ∧ laterAll.Nodup ∧
    laterAll.all lateAllRow = true := by
  have fixed : laterIndex ∈ laterAll ∧ laterAll.length = 125 ∧ laterAll.Nodup := by
    decide +kernel
  refine ⟨fixed.1, fixed.2.1, fixed.2.2, List.all_eq_true.mpr ?_⟩
  intro x hx
  obtain ⟨i, hi, hit⟩ := List.getElem_of_mem hx
  have hi' : i < 125 := by simpa only [fixed.2.1] using hi
  have checked := abdf_rows i hi'
  simpa [List.getD, List.getElem?_eq_getElem hi, hit] using checked

#print axioms late_ordinary_graph
#print axioms late_all_graph

end Holdout696.Wide

