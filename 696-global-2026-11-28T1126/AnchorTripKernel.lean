import TapeEquiv

namespace Holdout696.AnchorTrips

open Holdout696.TripTransducer

def takeOnes : List Bool → Nat × List Bool
  | true :: xs => let (n, tail) := takeOnes xs; (n+1, tail)
  | xs => (0, xs)

theorem takeOnes_sound (xs : List Bool) :
    xs = List.replicate (takeOnes xs).1 true ++ (takeOnes xs).2 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => rfl
    | true =>
      change true :: xs = List.replicate ((takeOnes xs).1+1) true ++ (takeOnes xs).2
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (true :: ·) ih

def prepend (a : Atom) : List Atom × List Bool → List Atom × List Bool
  | (rest, tail) => (a :: rest, tail)

def parse : Nat → List Bool → Option (List Atom × List Bool)
  | _+1, false :: xs => some ([], xs)
  | fuel+1, true :: false :: true :: xs => (parse fuel xs).map (prepend .token)
  | fuel+1, true :: true :: xs =>
    match takeOnes xs with
    | (n, false :: tail) => (parse fuel tail).map (prepend (.ordinary n))
    | _ => none
  | _, _ => none

theorem parse_sound {fuel : Nat} {xs : List Bool} {atoms : List Atom} {tail : List Bool}
    (h : parse fuel xs = some (atoms, tail)) :
    xs = inTape atoms ++ false :: tail := by
  induction fuel generalizing xs atoms tail with
  | zero => cases xs <;> simp [parse] at h
  | succ n ih =>
    cases xs with
    | nil => simp [parse] at h
    | cons first xs =>
      cases first with
      | false =>
        simp [parse] at h
        obtain ⟨rfl,rfl⟩ := h
        rfl
      | true =>
        cases xs with
        | nil => simp [parse] at h
        | cons second xs =>
          cases second with
          | false =>
            cases xs with
            | nil => simp [parse] at h
            | cons third xs =>
              cases third with
              | false => simp [parse] at h
              | true =>
                simp only [parse, Option.map_eq_some_iff] at h
                obtain ⟨⟨as, rest⟩, hp, hout⟩ := h
                cases hout
                simp [inTape, input, ih hp]
          | true =>
            cases ht : takeOnes xs with
            | mk length rem =>
              cases rem with
              | nil => simp [parse, ht] at h
              | cons stop rest =>
                cases stop with
                | true => simp [parse, ht] at h
                | false =>
                  simp only [parse, ht, Option.map_eq_some_iff] at h
                  obtain ⟨⟨as, tail'⟩, hp, hout⟩ := h
                  cases hout
                  have hx := takeOnes_sound xs
                  simp only [ht] at hx
                  simp [inTape, input, hx, ih hp, List.append_assoc]

structure Frame where
  cells : List Bool
  head : Int
  record : Int

def Frame.config (f : Frame) : Config :=
  ⟨[], f.cells, .a, f.head, f.record⟩

def Frame.key (f : Frame) : TapeKey :=
  tapeKey f.config

def result (f : Frame) (atoms : List Atom) (tail : List Bool) : Frame :=
  ⟨false :: retBit (nextState atoms) :: (paint atoms ++ true :: tail),
    f.head-1, max f.record (f.head+1+(inTape atoms).length)⟩

def one (f : Frame) : Option (Nat × Frame) :=
  match f.cells ++ [false, false] with
  | false :: body =>
    (parse (body.length+1) body).map fun (atoms, tail) =>
      (tripCost atoms, result f atoms tail)
  | _ => none

theorem one_sound {f out : Frame} {n : Nat} (h : one f = some (n,out)) :
    keyRun n f.key = some out.key := by
  cases hCells : f.cells ++ [false,false] with
  | nil => simp [one,hCells] at h
  | cons bit body =>
    cases bit with
    | true => simp [one,hCells] at h
    | false =>
      simp only [one,hCells,Option.map_eq_some_iff] at h
      obtain ⟨⟨atoms, tail⟩, hp, ht⟩ := h
      cases ht
      let padded : Frame := ⟨f.cells ++ [false,false],f.head,f.record⟩
      have hpad : padded.key = f.key := by
        have hzero : cellsKey (f.cells ++ [false,false]) = cellsKey f.cells :=
          key_append_blanks f.cells 2
        simp [padded,Frame.key,Frame.config,tapeKey,hzero]
      have hraw : run (tripCost atoms) padded.config = some (result f atoms tail).config := by
        change run (tripCost atoms)
          (atHead .a f.head f.record [] (f.cells ++ [false,false])) = _
        rw [hCells, parse_sound hp]
        simpa [pop_view, result, Frame.config, leftInput, atHead] using
          run_trip atoms [] tail f.head f.record
      have hk := run_respects_key (tripCost atoms) padded.config
      change _ = keyRun (tripCost atoms) padded.key at hk
      rw [hraw, hpad] at hk
      exact hk.symm

theorem keyRun_add (m n : Nat) (key : TapeKey) :
    keyRun (m+n) key = (keyRun m key).bind (keyRun n) := by
  induction m generalizing key with
  | zero => simp [keyRun]
  | succ m ih =>
    cases hs : keyStep key <;> simp [Nat.succ_add,keyRun,hs,ih]

def many : Nat → Frame → Option (Nat × Frame)
  | 0, start => some (0,start)
  | n+1, start => do
    let (first, middle) ← one start
    let (rest, finish) ← many n middle
    return (first+rest, finish)

theorem many_sound {passes n : Nat} {f out : Frame}
    (h : many passes f = some (n,out)) : keyRun n f.key = some out.key := by
  induction passes generalizing n f out with
  | zero =>
    simp [many] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | succ passes ih =>
    cases hop : one f with
    | none => simp [many,hop] at h
    | some v =>
      obtain ⟨first, mid⟩ := v
      cases hrest : many passes mid with
      | none => simp [many,hop,hrest] at h
      | some res =>
        obtain ⟨rest, finish⟩ := res
        simp [many,hop,hrest] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [keyRun_add, one_sound hop]
        exact ih hrest

def boundary (h r : Int) (width bits : Nat) : Frame :=
  ⟨(List.range width).map bits.testBit, h, r⟩

def checked (passes steps : Nat) (first last : Frame) : Bool :=
  match many passes first with
  | none => false
  | some (n, out) => n == steps && out.head == last.head &&
      out.record == last.record && cellsKey out.cells == cellsKey last.cells

theorem checked_sound {passes steps : Nat} {first last : Frame}
    (ok : checked passes steps first last = true) :
    keyRun steps first.key = some last.key := by
  cases h : many passes first with
  | none => simp [checked, h] at ok
  | some out =>
    obtain ⟨n, finish⟩ := out
    simp [checked,h,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨rfl, hHead⟩, hRecord⟩, hCells⟩ := ok
    have k : finish.key = last.key := by
      simp [Frame.key, Frame.config, tapeKey, hHead, hRecord, hCells]
    exact (many_sound h).trans (congrArg some k)

theorem reads_eq {xs ys : List Bool} (h : cellsKey xs = cellsKey ys) (i : Nat) :
    xs.getD i false = ys.getD i false := by
  induction i generalizing xs ys with
  | zero =>
    have eq : xs.headD false = ys.headD false := by
      rw [← key_read xs, ← key_read ys, h]
    cases xs <;> cases ys <;> simp_all [List.getD]
  | succ i ih =>
    have eq : cellsKey xs.tail = cellsKey ys.tail := by
      rw [← key_tail, ← key_tail, h]
    have e := ih eq
    cases xs <;> cases ys <;> simp_all [List.getD]

#print axioms checked_sound
#print axioms reads_eq

end Holdout696.AnchorTrips
