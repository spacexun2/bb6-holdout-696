import RightWindow125Batch0
import RightWindow125Batch1
import RightWindow125Batch2
import RightWindow125Batch3
import RightWindow125Batch4
import RightWindow125Batch5
import RightWindow125Batch6
import RightWindow125Batch7
import RightWindow125Batch8
import RightWindow125Batch9
import RightWindow125Batch10

namespace Holdout696.RightWindow125

open Wide

theorem graph_checked : ((List.range 86).all rowOK) = true := by
  change (([0, 1, 2, 3, 4, 5, 6, 7] ++
    [8, 9, 10, 11, 12, 13, 14, 15] ++
    [16, 17, 18, 19, 20, 21, 22, 23] ++
    [24, 25, 26, 27, 28, 29, 30, 31] ++
    [32, 33, 34, 35, 36, 37, 38, 39] ++
    [40, 41, 42, 43, 44, 45, 46, 47] ++
    [48, 49, 50, 51, 52, 53, 54, 55] ++
    [56, 57, 58, 59, 60, 61, 62, 63] ++
    [64, 65, 66, 67, 68, 69, 70, 71] ++
    [72, 73, 74, 75, 76, 77, 78, 79] ++
    [80, 81, 82, 83, 84, 85]).all rowOK) = true
  simp only [List.all_append, batch_0, batch_1, batch_2, batch_3, batch_4, batch_5, batch_6, batch_7, batch_8, batch_9, batch_10, Bool.and_self]

private theorem edge_ok_of_mem {w : List Bool} (hw : w ∈ windows) {q : State}
    (hq : q ∈ entries) : ∃ target, edgeOK w q target = true := by
  obtain ⟨word, hm, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have n := List.all_eq_true.mp graph_checked i (List.mem_range.mpr (by
    have ns : words.length = 86 := by decide
    simpa [ns] using hi))
  cases ht : targets[i]? with
  | none => simp [rowOK, List.getElem?_eq_getElem hi, ht] at n
  | some targets =>
    obtain ⟨a, b, d, f⟩ := targets
    simp [rowOK, List.getElem?_eq_getElem hi, ht] at n
    simp [entries] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨a, n.1.1.1⟩
    · exact ⟨b, n.1.1.2⟩
    · exact ⟨d, n.1.2⟩
    · exact ⟨f, n.2⟩

theorem checked_edge {w : List Bool} (hw : w ∈ windows) {q : State} (hq : q ∈ entries) :
    ∃ n r, scan125 424 (input w q) = some (n, false, r) ∧
      match r with
      | .finish e => 124 ≤ e.rightRecord ∧ output e ∈ windows
      | .stopped _ => True := by
  obtain ⟨target, h⟩ := edge_ok_of_mem hw hq
  cases hs : scan125 424 (input w q) with
  | none => simp [edgeOK, hs] at h
  | some val =>
    rcases val with ⟨n, bad, r⟩
    cases bad <;> cases r <;> simp_all [edgeOK]
    · rename_i e
      obtain ⟨hrec, code, hcode, hword⟩ := h
      have hmem : unpack 125 code ∈ windows :=
        List.mem_map.mpr ⟨code, List.mem_of_getElem? hcode, rfl⟩
      exact ⟨n, .finish e, ⟨rfl, rfl⟩, hrec, hword ▸ hmem⟩
    · exact ⟨n, _, ⟨rfl, rfl⟩, trivial⟩

#print axioms graph_checked
#print axioms checked_edge

end Holdout696.RightWindow125
