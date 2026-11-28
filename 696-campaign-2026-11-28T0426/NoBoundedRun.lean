import RawFrontierMove

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.TripTransducer

/-- A raw finite witness either executes the undefined halt or reaches
    the specified rightmost coordinate. -/
def HitsOrHalts (cut : Int) (initial : Config) : Prop :=
  ∃ steps, run steps initial = none ∨
    ∃ reached, run steps initial = some reached ∧ cut ≤ reached.rightRecord

private theorem prependWitness {cut : Int} {start mid : Config} {elapsed : Nat}
    (arrival : run elapsed start = some mid) (later : HitsOrHalts cut mid) :
    HitsOrHalts cut start := by
  obtain ⟨n,stop|⟨endState,reached,right⟩⟩ := later
  · exact ⟨elapsed+n,Or.inl (by rw [run_add,arrival]; exact stop)⟩
  · exact ⟨elapsed+n,Or.inr ⟨endState,by rw [run_add,arrival]; exact reached,right⟩⟩

private theorem successfulFirstIsOrdinary (atoms : List Atom) (tail : List Bool)
    (front : ((inTape atoms) ++ false::tail).take 2 = [true,true]) :
    ∃ extra rest, atoms = .ordinary extra :: rest := by
  cases atoms with
  | nil => simp [inTape] at front
  | cons a rest =>
    cases a with
    | token => simp [inTape,input] at front
    | ordinary extra => exact ⟨extra,rest,rfl⟩

private theorem leadingAfter (extra : Nat) (rest : List Atom) (tail : List Bool) :
    (leadingOnes extra ++ (paint (.ordinary extra::rest) ++ true::tail)).take 2 = [true,true] := by
  cases extra <;> rfl

private theorem leadingLength (extra : Nat) (h : Int) :
    nextHead extra h + (leadingOnes extra).length = h := by
  cases extra <;> simp [nextHead,leadingOnes] <;> omega

theorem normalizedCutOrHalt (cut head record : Int) (body : List Bool)
    (front : (body++[false,false]).take 2 = [true,true])
    (frozenBeyond : cut ≤ head+1+body.length) :
    HitsOrHalts cut (atHead .a head record [] (false::(body++[false,false]))) := by
  obtain ⟨atoms,tail,returned|fatal⟩ := parses_with_blanks body
  · obtain ⟨extra,rest,ordinary⟩ := successfulFirstIsOrdinary atoms tail (returned ▸ front)
    subst atoms
    let atoms := .ordinary extra::rest
    let length := (inTape atoms).length
    let stop := head+1+(length:Int)
    let cost := tripCost atoms + extraCost extra
    let after := leadingOnes extra ++ (paint atoms ++ true::tail)
    let rawAfter := atHead .a (nextHead extra head) (max record stop) [] (false::after)
    have correct : run cost (atHead .a head record [] (false::(body++[false,false]))) =
        some rawAfter := by
      rw [returned]
      exact normalizeLeading extra rest tail head record
    by_cases already : cut ≤ max record stop
    · exact ⟨cost,Or.inr ⟨rawAfter,correct,already⟩⟩
    have before : length+1 ≤ body.length := by
      have bound : max record stop < cut := by omega
      have included := Int.le_max_right record stop
      have strict : stop < cut := by omega
      change head+1+(length:Int) < cut at strict
      omega
    have tailEq : tail = body.drop (length+1) ++ [false,false] := by
      have h := congrArg (List.drop (length+1)) returned
      rw [List.drop_append_of_le_length before] at h
      have cutOff : (inTape atoms ++ false::tail).drop (length+1) = tail := by
        rw [List.drop_append]
        have taken : (inTape atoms).drop (length+1) = [] := List.drop_eq_nil_of_le (by
          change length ≤ length+1
          omega)
        rw [taken]
        change (false::tail).drop (length+1-length) = tail
        have one : length+1-length=1 := by omega
        rw [one]
        rfl
      rw [cutOff] at h
      exact h.symm
    let nextBody := leadingOnes extra ++ (paint atoms ++ true :: body.drop (length+1))
    have afterEq : after = nextBody++[false,false] := by
      simp [after,nextBody,tailEq,List.append_assoc]
    have frontNext : (nextBody++[false,false]).take 2 = [true,true] := by
      rw [← afterEq]
      exact leadingAfter extra rest tail
    have wlen : nextBody.length = (leadingOnes extra).length+body.length := by
      simp only [nextBody,List.length_append,List.length_cons,List.length_drop,paintLength]
      change (leadingOnes extra).length+(length+(body.length-(length+1)+1)) = _
      omega
    have frozenNext : cut ≤ nextHead extra head+1+nextBody.length := by
      have retreat := leadingLength extra head
      rw [wlen]
      omega
    have keptSentinel : false ∈ tail := by simp [tailEq]
    have move : ConfinedReturn (body++[false,false]) after := by
      rw [returned]
      exact .complete extra rest tail keptSentinel
    have smaller := frontierMoveReduces (confinedReturnDropsRank move)
    have now : rawAfter = atHead .a (nextHead extra head) (max record stop) [] 
        (false::(nextBody++[false,false])) := by simp [rawAfter,afterEq]
    rw [now] at correct
    exact prependWitness correct
      (normalizedCutOrHalt cut (nextHead extra head) (max record stop) nextBody frontNext frozenNext)
  · rw [fatal]
    obtain ⟨halted,arrival,read,_,bits⟩ := read_f_after_atoms atoms [] (false::tail) head record
    have bad : step halted = none := by simp [step,read,bits,rule]
    exact ⟨1+(rightTotal atoms+2)+1,Or.inl (by
      rw [run_add,arrival]
      simp [run,bad])⟩
termination_by frontierRank (wordFlags (body++[false,false]))
decreasing_by
  change frontierRank (wordFlags (nextBody++[false,false])) <
    frontierRank (wordFlags (body++[false,false]))
  rw [← afterEq]
  exact smaller

private theorem hitsOrHaltsKey (cut : Int) {a b : Config} (same : tapeKey a = tapeKey b)
    (fromB : HitsOrHalts cut b) : HitsOrHalts cut a := by
  obtain ⟨n,halt|⟨reached,arrived,right⟩⟩ := fromB
  · have equality := run_respects_key n a
    rw [same,← run_respects_key,halt] at equality
    cases ha : run n a with
    | none => exact ⟨n,Or.inl ha⟩
    | some c => simp [ha] at equality
  · obtain ⟨actual,arrival,key⟩ := transfer_run same arrived
    exact ⟨n,Or.inr ⟨actual,arrival,by
      have recordEq := congrArg TapeKey.record key
      change actual.rightRecord = reached.rightRecord at recordEq
      simpa [recordEq] using right⟩⟩

theorem blankCutOrHalt (cut : Int) :
    HitsOrHalts cut (atHead .a 0 0 [] []) := by
  let extra := (cut-2).toNat
  let body := true::true::List.replicate extra false
  let initial := atHead .a (-1) 1 [] [false,true,true]
  have start : run 3 (atHead .a 0 0 [] []) = some initial := rfl
  have size : cut ≤ (-1:Int)+1+body.length := by
    simp [body,extra]
    omega
  have consequence := normalizedCutOrHalt cut (-1) 1 body (by rfl) size
  have zeroBody : cellsKey (List.replicate extra false) = 0 := by
    simpa [cellsKey] using key_append_blanks [] extra
  have zeros : cellsKey (List.replicate extra false ++ [false,false]) = 0 :=
    (key_append_blanks (List.replicate extra false) 2).trans zeroBody
  have same : tapeKey initial = tapeKey (atHead .a (-1) 1 [] (false::(body++[false,false]))) := by
    simp [initial,tapeKey,atHead,cellsKey,body,zeros]
  exact prependWitness start (hitsOrHaltsKey cut same consequence)

/-- For the original implicit blank tape, either raw execution halts or
    its right record is unbounded. The implication below isolates the
    nonhalting case without a bounded-search hypothesis. -/
theorem infiniteBlankRunHasUnboundedRight
    (forever : ∀ n, ∃ c, run n (atHead .a 0 0 [] []) = some c) (cut : Int) :
    ∃ n c, run n (atHead .a 0 0 [] []) = some c ∧ cut ≤ c.rightRecord := by
  obtain ⟨n,halt|⟨reached,arrived,right⟩⟩ := blankCutOrHalt cut
  · obtain ⟨c,h⟩ := forever n
    rw [h] at halt
    contradiction
  · exact ⟨n,reached,arrived,right⟩

private theorem crossingOnNewRecord {before after : Config} (cut : Int)
    (acted : step before = some after) (prior : before.rightRecord < cut)
    (raised : cut ≤ after.rightRecord) : cut ≤ after.head := by
  unfold step at acted
  cases op : rule before.state (before.right.headD false) with
  | none =>
    rw [op] at acted
    contradiction
  | some instruction =>
    rw [op] at acted
    cases direction : instruction.move <;> simp [direction] at acted <;>
      subst after <;> simp_all <;> omega

theorem recordedCutWasVisited (start finish : Config) (n : Nat) (cut : Int)
    (initially : start.rightRecord < cut) (executed : run n start = some finish)
    (recorded : cut ≤ finish.rightRecord) :
    ∃ m c, m ≤ n ∧ run m start = some c ∧ cut ≤ c.head := by
  induction n generalizing finish with
  | zero =>
    simp [run] at executed
    subst finish
    omega
  | succ n ih =>
    have composed := executed
    rw [run_add] at composed
    cases prior : run n start with
    | none => simp [prior] at composed
    | some c =>
      by_cases found : cut ≤ c.rightRecord
      · obtain ⟨m,s,earlier,hr,hc⟩ := ih c prior found
        exact ⟨m,s,by omega,hr,hc⟩
      · have moved : step c = some finish := by
          simpa [prior,run] using composed
        exact ⟨n+1,finish,by omega,executed,crossingOnNewRecord cut moved (by omega) recorded⟩

theorem blankVisitsOrHalts (cut : Int) :
    (∃ n, run n (atHead .a 0 0 [] []) = none) ∨
    (∃ n c, run n (atHead .a 0 0 [] []) = some c ∧ cut ≤ c.head) := by
  by_cases now : cut ≤ 0
  · exact .inr ⟨0,_,rfl,now⟩
  obtain ⟨n,halt|⟨finish,arrived,vis⟩⟩ := blankCutOrHalt cut
  · exact .inl ⟨n,halt⟩
  · obtain ⟨m,c,_,h,p⟩ := recordedCutWasVisited _ finish n cut (by simpa [atHead] using now) arrived vis
    exact .inr ⟨m,c,h,p⟩

#print axioms normalizedCutOrHalt
#print axioms blankCutOrHalt
#print axioms infiniteBlankRunHasUnboundedRight
#print axioms blankVisitsOrHalts

end Holdout696.PairedClocks
