import LateWindowData

namespace Holdout696.Wide

def nextZero : List Bool → Nat → Option Nat
  | [], _ => none
  | false :: _, n => some n
  | true :: rest, n => nextZero rest (n+1)

def firstDouble : List Bool → Nat → Option Nat
  | [], _ => none
  | bit :: rest, n =>
    if (!bit && !rest.headD true) then some n else firstDouble rest (n+1)

def neighboringSurvives (w : List Bool) (rightFirst : Nat) : Bool :=
  match nextZero (w.drop (rightFirst+1)) (rightFirst+1) with
  | none => false
  | some p => (p-rightFirst) % 3 == 0

def interfaceRow (i : Nat) : Bool :=
  let w := word data i
  (w.headD true || neighboringSurvives w 0) &&
  (match firstDouble (w.take 29) 0 with
   | none => true
   | some q => neighboringSurvives w (q+1))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part0 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (0+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part8 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (8+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part16 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (16+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part24 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (24+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part32 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (32+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part40 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (40+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part48 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (48+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part56 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (56+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part64 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (64+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part72 : ∀ i : Fin 8, interfaceRow (laterOrdinary.getD (72+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem part80 : ∀ i : Fin 2, interfaceRow (laterOrdinary.getD (80+i.val) 510) = true := by
  decide +kernel

private theorem validPart (j : Nat) (hj : j < 82) :
    interfaceRow (laterOrdinary.getD j 510) = true := by
  by_cases h0 : j < 8
  · have he : 0+(j-0) = j := by omega
    simpa only [he] using part0 ⟨j-0, by omega⟩
  by_cases h8 : j < 16
  · have he : 8+(j-8) = j := by omega
    simpa only [he] using part8 ⟨j-8, by omega⟩
  by_cases h16 : j < 24
  · have he : 16+(j-16) = j := by omega
    simpa only [he] using part16 ⟨j-16, by omega⟩
  by_cases h24 : j < 32
  · have he : 24+(j-24) = j := by omega
    simpa only [he] using part24 ⟨j-24, by omega⟩
  by_cases h32 : j < 40
  · have he : 32+(j-32) = j := by omega
    simpa only [he] using part32 ⟨j-32, by omega⟩
  by_cases h40 : j < 48
  · have he : 40+(j-40) = j := by omega
    simpa only [he] using part40 ⟨j-40, by omega⟩
  by_cases h48 : j < 56
  · have he : 48+(j-48) = j := by omega
    simpa only [he] using part48 ⟨j-48, by omega⟩
  by_cases h56 : j < 64
  · have he : 56+(j-56) = j := by omega
    simpa only [he] using part56 ⟨j-56, by omega⟩
  by_cases h64 : j < 72
  · have he : 64+(j-64) = j := by omega
    simpa only [he] using part64 ⟨j-64, by omega⟩
  by_cases h72 : j < 80
  · have he : 72+(j-72) = j := by omega
    simpa only [he] using part72 ⟨j-72, by omega⟩
  have he : 80+(j-80) = j := by omega
  simpa only [he] using part80 ⟨j-80, by omega⟩

theorem interface_survival (i : Nat) (hi : i ∈ laterOrdinary) : interfaceRow i = true := by
  have hlen : laterOrdinary.length = 82 := by decide +kernel
  obtain ⟨j, hj, hit⟩ := List.getElem_of_mem hi
  have hj' : j < 82 := by simpa only [hlen] using hj
  simpa [List.getD, List.getElem?_eq_getElem hj, hit] using validPart j hj'

#print axioms interface_survival

end Holdout696.Wide

