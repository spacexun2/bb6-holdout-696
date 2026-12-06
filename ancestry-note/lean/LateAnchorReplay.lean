import LateAnchorPath

namespace Holdout696.LateAnchor

open AnchorTrips TripTransducer

private theorem step_left {c out : Config} {action : Instruction}
    (instruction : rule c.state (c.right.headD false) = some action)
    (execution : step c = some out) :
    out.left = match action.move with
      | .left => c.left.tail
      | .right => action.write :: c.left := by
  cases action with
  | mk bit move next =>
    unfold step at execution
    rw [instruction] at execution
    cases move <;>
      simp at execution <;>
      subst out <;> rfl

/-- Forgetting explicit trailing blanks preserves the left list when the two
    runs start with the same left list. Both runs take the same moves. -/
private theorem match_left {n : Nat} {a b finalB : Config}
    (key : tapeKey a = tapeKey b) (left : a.left = b.left)
    (hb : run n b = some finalB) :
    ∃ finalA, run n a = some finalA ∧ tapeKey finalA = tapeKey finalB ∧
      finalA.left = finalB.left := by
  induction n generalizing a b with
  | zero =>
    have hb' : b = finalB := by simpa [run] using hb
    subst finalB
    exact ⟨a, rfl, key, left⟩
  | succ n ih =>
    rw [run, Option.bind_eq_some_iff] at hb
    obtain ⟨nextB, firstB, restB⟩ := hb
    have firstKey := (step_respects_key a).trans
      (congrArg keyStep key |>.trans (step_respects_key b).symm)
    rw [firstB] at firstKey
    cases firstA : step a with
    | none => simp [firstA] at firstKey
    | some nextA =>
      have nextKey : tapeKey nextA = tapeKey nextB := by
        simpa [firstA] using firstKey
      have hState : a.state = b.state := congrArg TapeKey.state key
      have hRead : a.right.headD false = b.right.headD false := by
        rw [← key_read a.right, ← key_read b.right]
        exact congrArg (fun k : TapeKey => k.right % 2 == 1) key
      have sameRule : rule a.state (a.right.headD false) =
          rule b.state (b.right.headD false) := by rw [hRead, hState]
      cases instruction : rule b.state (b.right.headD false) with
      | none =>
        unfold step at firstB
        rw [instruction] at firstB
        contradiction
      | some action =>
        have nextLeft : nextA.left = nextB.left := by
          rw [step_left (sameRule.trans instruction) firstA, step_left instruction firstB,
            left]
        obtain ⟨finalA, restA, outKey, outLeft⟩ := ih nextKey nextLeft restB
        exact ⟨finalA, by simpa [run, firstA] using restA, outKey, outLeft⟩

private theorem one_raw_with_empty_left {c : Config} {f next : Frame} {cost : Nat}
    (key : tapeKey c = f.key) (empty : c.left = [])
    (check : one f = some (cost, next)) :
    ∃ out, run cost c = some out ∧ tapeKey out = next.key ∧ out.left = [] := by
  cases hCells : f.cells ++ [false, false] with
  | nil => simp [one, hCells] at check
  | cons bit body =>
    cases bit with
    | true => simp [one, hCells] at check
    | false =>
      simp only [one, hCells, Option.map_eq_some_iff] at check
      obtain ⟨⟨atoms, tail⟩, parsed, output⟩ := check
      cases output
      let padded : Frame := ⟨f.cells ++ [false, false], f.head, f.record⟩
      have hzero : cellsKey (f.cells ++ [false, false]) = cellsKey f.cells :=
        key_append_blanks f.cells 2
      have paddedKey : f.key = tapeKey padded.config := by
        simp [padded, Frame.key, Frame.config, tapeKey, hzero]
      have exactRun :
          run (tripCost atoms) padded.config = some (result f atoms tail).config := by
        change run (tripCost atoms)
          (atHead .a f.head f.record [] (f.cells ++ [false, false])) = _
        rw [hCells, parse_sound parsed]
        simpa [pop_view, result, Frame.config, leftInput, atHead] using
          run_trip atoms [] tail f.head f.record
      exact match_left (key.trans paddedKey) empty exactRun

theorem TripPath.lift {passes steps : Nat} {a b : TapeKey} {c : Config}
    (path : TripPath passes steps a b) (key : tapeKey c = a) (empty : c.left = []) :
    ∃ out, run steps c = some out ∧ tapeKey out = b ∧ out.left = [] := by
  induction path generalizing c with
  | nil => exact ⟨c, rfl, key, empty⟩
  | cons trip _ ih =>
    obtain ⟨middle, first, middleKey, middleLeft⟩ := one_raw_with_empty_left key empty trip
    obtain ⟨out, rest, outKey, outLeft⟩ := ih middleKey middleLeft
    exact ⟨out, by simpa [run_add, first] using rest, outKey, outLeft⟩

end Holdout696.LateAnchor
