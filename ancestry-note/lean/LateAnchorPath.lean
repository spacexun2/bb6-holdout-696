import AnchorTripKernel

namespace Holdout696.LateAnchor

open AnchorTrips TripTransducer

/-- Each edge is one successful application of the certified complete-trip
    transducer. The two indices count complete trips and raw steps. The keys
    allow adjacent certificates to use different explicit zero padding. -/
inductive TripPath : Nat → Nat → TapeKey → TapeKey → Prop
  | nil (key : TapeKey) : TripPath 0 0 key key
  | cons {passes cost rest : Nat} {start next : Frame} {finish : TapeKey}
      (trip : one start = some (cost, next))
      (later : TripPath passes rest next.key finish) :
      TripPath (1 + passes) (cost + rest) start.key finish

theorem TripPath.append {i j m n : Nat} {a b c : TapeKey}
    (front : TripPath i m a b) (back : TripPath j n b c) :
    TripPath (i + j) (m + n) a c := by
  induction front with
  | nil => simpa using back
  | cons trip _ ih =>
    simpa only [Nat.add_assoc] using TripPath.cons trip (ih back)

theorem TripPath.sound {passes steps : Nat} {a b : TapeKey}
    (path : TripPath passes steps a b) : keyRun steps a = some b := by
  induction path with
  | nil => rfl
  | cons trip _ ih => rw [keyRun_add, one_sound trip, Option.bind_some, ih]

private theorem path_of_many {passes steps : Nat} {start finish : Frame}
    (h : many passes start = some (steps, finish)) :
    TripPath passes steps start.key finish.key := by
  induction passes generalizing steps start finish with
  | zero =>
    simp [many] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil _
  | succ passes ih =>
    cases hOne : one start with
    | none => simp [many, hOne] at h
    | some output =>
      obtain ⟨cost, next⟩ := output
      cases hMany : many passes next with
      | none => simp [many, hOne, hMany] at h
      | some output =>
        obtain ⟨rest, last⟩ := output
        simp [many, hOne, hMany] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa only [Nat.add_comm 1 passes] using TripPath.cons hOne (ih hMany)

theorem TripPath.of_checked {passes steps : Nat} {start finish : Frame}
    (h : checked passes steps start finish = true) :
    TripPath passes steps start.key finish.key := by
  cases hMany : many passes start with
  | none => simp [checked, hMany] at h
  | some output =>
    obtain ⟨cost, last⟩ := output
    simp [checked, hMany, Bool.and_eq_true] at h
    obtain ⟨⟨⟨rfl, head⟩, record⟩, cells⟩ := h
    have key : last.key = finish.key := by
      simp [Frame.key, Frame.config, tapeKey, head, record, cells]
    rw [← key]
    exact path_of_many hMany

end Holdout696.LateAnchor
