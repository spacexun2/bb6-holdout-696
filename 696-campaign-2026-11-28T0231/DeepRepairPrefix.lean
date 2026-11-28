import TripTransducer

namespace Holdout696.PairedClocks

open Holdout696 Holdout696.TripTransducer

theorem output_length (q : State) (a : Atom) : (output q a).length = (input a).length := by
  cases a with
  | token => rfl
  | ordinary extra =>
    cases extra with
    | zero => rfl
    | succ k => simp [output,input]

theorem paint_split (pre post : List Atom) :
    ∃ written : List Bool, paint (pre ++ post) = written ++ paint post ∧
      written.length = (inTape pre).length := by
  induction pre with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a more ih =>
    obtain ⟨written,h,l⟩ := ih
    refine ⟨output (nextState (more ++ post)) a ++ written, ?_, ?_⟩
    · simp only [List.cons_append,paint,h,List.append_assoc]
    · simp [inTape,output_length,l]

def afterTokens (extra : Nat) (tail : List Atom) : List Atom := .ordinary (extra+2) :: tail

theorem nextState_after_tokens (m extra : Nat) (tail : List Atom) :
    nextState (List.replicate m .token ++ afterTokens extra tail) = .e := by
  cases m <;> simp [List.replicate_succ,afterTokens,nextState,retState]

private theorem replicate_join (a b : Nat) :
    List.replicate (a+b) true = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem paint_safe_tokens (m extra : Nat) (tail : List Atom) :
    paint (List.replicate m .token ++ afterTokens extra tail) =
      List.replicate (3*m+extra+1) true ++ false :: true :: true ::
        retBit (nextState tail) :: paint tail := by
  induction m with
  | zero =>
    simp [afterTokens,paint,output]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [paint,nextState_after_tokens,output,retBit,ih]
    have h : 3*(m+1)+extra+1 = 3+(3*m+extra+1) := by omega
    rw [h,replicate_join 3 (3*m+extra+1)]
    rfl

theorem precedingOrdinaryEndsInHole (extra : Nat) :
    ∃ before : List Bool, output .e (.ordinary extra) = before ++ [false] ∧
      before.length+1 = (input (.ordinary extra)).length := by
  cases extra with
  | zero => exact ⟨[true,true], rfl,rfl⟩
  | succ k =>
    refine ⟨List.replicate k true ++ [false,true,true], ?_, ?_⟩
    · simp [output,retBit,List.append_assoc]
    · simp [input]

/-- The gap-two episode and its following long ordinary atom are inside a
    completed raw trip. The old predecessor hole survives and the next written
    hole follows it after exactly the displayed run of ones. -/
theorem safeInteriorReturn (prefixAtoms tailAtoms : List Atom)
    (predecessor m extra : Nat) (l w : List Bool) (h r : Int) :
    let before := prefixAtoms ++ [.ordinary predecessor]
    let all := before ++ (List.replicate m .token ++ afterTokens extra tailAtoms)
    ∃ written after : List Bool,
      written.length+1 = (inTape before).length ∧
      run (tripCost all) (atHead .a h r l (false :: (inTape all ++ false :: w))) =
      some (leftInput .a (h-1) (max r (h+1+(inTape all).length)) l
        (retBit (nextState all) ::
          (written ++ [false] ++ List.replicate (3*m+extra+1) true ++ false :: after))) := by
  dsimp only
  let rest := List.replicate m .token ++ afterTokens extra tailAtoms
  let front := prefixAtoms ++ [.ordinary predecessor]
  change ∃ written after : List Bool,
    written.length+1 = (inTape front).length ∧
    run (tripCost (front ++ rest)) _ = some (leftInput .a (h-1) _ l _)
  obtain ⟨oldPrefix,hp,hlen⟩ := paint_split prefixAtoms (.ordinary predecessor :: rest)
  obtain ⟨chunk,hc,clen⟩ := precedingOrdinaryEndsInHole predecessor
  refine ⟨oldPrefix++chunk, true :: true :: retBit (nextState tailAtoms) :: (paint tailAtoms ++ true :: w), ?_, ?_⟩
  · have hl : (inTape front).length = (inTape prefixAtoms).length + (input (.ordinary predecessor)).length := by
      simp [front,inTape,List.flatMap_append]
    rw [hl,List.length_append,hlen,← clen]
    omega
  · have paintAll : paint (front ++ rest) =
        oldPrefix ++ chunk ++ [false] ++ List.replicate (3*m+extra+1) true ++
          false :: true :: true :: retBit (nextState tailAtoms) :: paint tailAtoms := by
      simp only [front,List.append_assoc,List.singleton_append,hp,paint]
      have ht : nextState rest = .e := nextState_after_tokens m extra tailAtoms
      rw [ht,hc]
      unfold rest
      rw [paint_safe_tokens]
      simp [List.append_assoc]
    rw [run_trip,pop_view,paintAll]
    simp [front,rest,List.append_assoc]

#print axioms paint_safe_tokens
#print axioms safeInteriorReturn

end Holdout696.PairedClocks
