import Std

namespace R02G1

universe u

variable {Word : Type u}

inductive Returns (P : Word → Word → Nat → Prop) : Nat → Word → Word → Nat → Prop
  | zero (w : Word) : Returns P 0 w w 0
  | step {w v y : Word} {c n t : Nat} :
      P w v c → Returns P n v y t → Returns P (n+1) w y (c+t)

theorem Returns.append {P : Word → Word → Nat → Prop}
    {n m t s : Nat} {x y z : Word} :
    Returns P n x y t → Returns P m y z s → Returns P (n+m) x z (t+s) := by
  intro hs ht
  induction hs with
  | zero => simpa using ht
  | @step w v y c n t htail hrest ih =>
    have h := Returns.step htail (ih ht)
    simpa only [Nat.add_assoc, Nat.add_comm 1 m] using h

def cubeCount : Nat → Nat
  | 0 => 0
  | m+1 => (cubeCount m + 1) + cubeCount m

def cubeCost (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => (cubeCost cost m + cost m) + cubeCost cost m

theorem cubeCount_eq (m : Nat) : cubeCount m + 1 = 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [cubeCount,Nat.pow_succ]
    omega

theorem replicate_extend (n : Nat) (b : Bool) :
    List.replicate (n+1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons b) ih

/-- Each borrow guard is checked on physical tape and implies correctness
    for any contents of the selected higher slots. The theorem composes
    those isolated borrows into an exact batch of returns. -/
theorem sparseCountdown
    (pack : List Bool → Word) (P : Word → Word → Nat → Prop) (cost : Nat → Nat)
    (m : Nat)
    (borrow : ∀ i, i < m → ∀ suffix,
      P (pack (List.replicate i false ++ true::suffix))
        (pack (List.replicate i true ++ false::suffix)) (cost i))
    (suffix : List Bool) :
    Returns P (cubeCount m)
      (pack (List.replicate m true ++ suffix))
      (pack (List.replicate m false ++ suffix)) (cubeCost cost m) := by
  induction m generalizing suffix with
  | zero => exact Returns.zero _
  | succ m ih =>
    have lower := ih (fun i hi tail => borrow i (by omega) tail)
    have lower₁ := lower (true::suffix)
    have lower₂ := lower (false::suffix)
    have top := Returns.step (borrow m (Nat.lt_succ_self _) suffix) (Returns.zero _)
    simp only [Nat.add_zero] at top
    have interval := (lower₁.append top).append lower₂
    simpa only [cubeCount,cubeCost,replicate_extend,List.append_assoc,List.singleton_append]
      using interval

#print axioms cubeCount_eq
#print axioms Returns.append
#print axioms sparseCountdown

end R02G1
