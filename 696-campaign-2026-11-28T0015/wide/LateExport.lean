import LateInterface
import LateWindow

namespace Holdout696.Wide

def packedDescending : List Nat → Bool
  | a :: b :: rest => a == b+3 && packedDescending (b :: rest)
  | _ => true

def mightExport (i : Nat) : Bool :=
  let w := word data i ++ [false, false, false]
  match firstDouble w 0 with
  | none => false
  | some q =>
    let holes := ((List.range (q+1)).filter (fun j => !(w.getD j true))).reverse
    let block := holes.takeWhile (fun j => j % 3 == q % 3)
    block.getLastD 119 < 3 && packedDescending block

def exportRow (i : Nat) : Bool :=
  let marked := [397, 411, 496].contains i
  (mightExport i == marked) &&
  (!marked || firstDouble (word data i) 0 == some 2)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export0 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (0+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export8 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (8+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export16 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (16+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export24 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (24+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export32 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (32+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export40 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (40+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export48 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (48+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export56 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (56+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export64 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (64+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export72 : ∀ i : Fin 8, exportRow (laterOrdinary.getD (72+i.val) 510) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem export80 : ∀ i : Fin 2, exportRow (laterOrdinary.getD (80+i.val) 510) = true := by
  decide +kernel
private theorem validExport (j : Nat) (hj : j < 82) :
    exportRow (laterOrdinary.getD j 510) = true := by
  by_cases h0 : j < 8
  · have he : 0+(j-0) = j := by omega
    simpa only [he] using export0 ⟨j-0, by omega⟩
  by_cases h8 : j < 16
  · have he : 8+(j-8) = j := by omega
    simpa only [he] using export8 ⟨j-8, by omega⟩
  by_cases h16 : j < 24
  · have he : 16+(j-16) = j := by omega
    simpa only [he] using export16 ⟨j-16, by omega⟩
  by_cases h24 : j < 32
  · have he : 24+(j-24) = j := by omega
    simpa only [he] using export24 ⟨j-24, by omega⟩
  by_cases h32 : j < 40
  · have he : 32+(j-32) = j := by omega
    simpa only [he] using export32 ⟨j-32, by omega⟩
  by_cases h40 : j < 48
  · have he : 40+(j-40) = j := by omega
    simpa only [he] using export40 ⟨j-40, by omega⟩
  by_cases h48 : j < 56
  · have he : 48+(j-48) = j := by omega
    simpa only [he] using export48 ⟨j-48, by omega⟩
  by_cases h56 : j < 64
  · have he : 56+(j-56) = j := by omega
    simpa only [he] using export56 ⟨j-56, by omega⟩
  by_cases h64 : j < 72
  · have he : 64+(j-64) = j := by omega
    simpa only [he] using export64 ⟨j-64, by omega⟩
  by_cases h72 : j < 80
  · have he : 72+(j-72) = j := by omega
    simpa only [he] using export72 ⟨j-72, by omega⟩
  have he : 80+(j-80) = j := by omega
  simpa only [he] using export80 ⟨j-80, by omega⟩

theorem export_classifier (i : Nat) (hi : i ∈ laterOrdinary) : exportRow i = true := by
  have hlen : laterOrdinary.length = 82 := late_ordinary_graph.2.1
  obtain ⟨j, hj, hit⟩ := List.getElem_of_mem hi
  have hj' : j < 82 := by simpa only [hlen] using hj
  simpa [List.getD, List.getElem?_eq_getElem hj, hit] using validExport j hj'

def syntheticTape : Config := ⟨[], bits "0111101" ++ word data 397, .a, 0, 125⟩

def goA (i : Nat) : Nat :=
  match edge data .a i with
  | .go j _ => j
  | .fail _ _ => 999

theorem synthetic_export :
    let before := syntheticTape
    let mid := (run 30 before).getD before
    let after := (run 52 before).getD before
    (List.range 8).foldl (fun i _ => goA i) laterIndex = 397 ∧
    noTypeTwo (before.right.tail.take 120) false 0 = true ∧
    run 30 before = some mid ∧ mid.head = -2 ∧ mid.state = .a ∧
    (mid.right.drop 7).take 9 = bits "001111110" ∧
    run 52 before = some after ∧ after.head = -4 ∧ after.state = .a ∧
    (after.right.drop 3).take 15 = false :: (List.replicate 13 true ++ [false]) := by
  decide +kernel

#print axioms export_classifier
#print axioms synthetic_export

end Holdout696.Wide

