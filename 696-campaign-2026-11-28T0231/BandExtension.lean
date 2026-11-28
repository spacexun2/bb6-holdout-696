import Std

namespace Holdout696.PairedClocks.BandExtension

def sameBelow (n u v : Nat) : Prop := ∀ i < n, u.testBit i = v.testBit i

def affine (growth feed value : Nat) : Nat :=
  (Nat.xor (Nat.xor value (value <<< 3)) feed) <<< growth

def upper (value low : Nat) : Nat := (value >>> low) <<< low

def shallow (distance value : Nat) : Nat :=
  Nat.xor (Nat.xor value (3 <<< (distance-2))) (upper value (distance-1) <<< 3)

theorem upper_bit (value low j : Nat) :
    (upper value low).testBit j = if low ≤ j then value.testBit j else false := by
  simp only [upper,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : low ≤ j
  · have hj : low+(j-low)=j := by omega
    simp [h,hj]
  · simp [h]

theorem shift_sameBelow {n a b : Nat} (h : sameBelow n a b) (byCount : Nat) :
    sameBelow n (a <<< byCount) (b <<< byCount) := by
  intro j hj
  by_cases s : byCount ≤ j
  · simp [s, h (j-byCount) (by omega)]
  · simp [s]

theorem shift_opens_prefix {n a b : Nat} (h : sameBelow n a b) (g : Nat) :
    sameBelow (n+g) (a <<< g) (b <<< g) := by
  intro j hj
  by_cases z : g ≤ j
  · simp [z,h (j-g) (by omega)]
  · simp [z]

theorem xor_sameBelow {n a b c d : Nat} (h : sameBelow n a b) (g : sameBelow n c d) :
    sameBelow n (Nat.xor a c) (Nat.xor b d) := by
  intro j hj
  simp [h j hj,g j hj]

theorem upper_sameBelow {n a b : Nat} (h : sameBelow n a b) (k : Nat) :
    sameBelow n (upper a k) (upper b k) := by
  intro j hj
  simp [upper_bit,h j hj]

theorem affine_sameBelow {n a b : Nat} (h : sameBelow n a b) (g feed : Nat) :
    sameBelow n (affine g feed a) (affine g feed b) :=
  shift_sameBelow (xor_sameBelow (xor_sameBelow h (shift_sameBelow h 3)) (fun _ _ => rfl)) g

theorem shallow_sameBelow {n a b : Nat} (h : sameBelow n a b) (d : Nat) :
    sameBelow n (shallow d a) (shallow d b) :=
  xor_sameBelow (xor_sameBelow h (fun _ _ => rfl)) (shift_sameBelow (upper_sameBelow h (d-1)) 3)

theorem active_no_growth_outer (n feed value : Nat) (hn : 3 ≤ n) (hf : feed < 2^n) :
    (affine 0 feed value).testBit n = xor (value.testBit n) (value.testBit (n-3)) := by
  simp [affine,hn,Nat.testBit_lt_two_pow hf]

theorem active_growth_outer (n feed value : Nat) (hn : 5 ≤ n) (hf : feed < 2^(n-2)) :
    (affine 2 feed value).testBit n = xor (value.testBit (n-2)) (value.testBit (n-5)) := by
  have h2 : 2 ≤ n := by omega
  have h3 : 3 ≤ n-2 := by omega
  have ha : n-2-3=n-5 := by omega
  simp [affine,h2,h3,ha,Nat.testBit_lt_two_pow hf]

theorem inside_shallow_outer (n d value : Nat) (hn : 5 ≤ n) (hd : 2 ≤ d) (hinside : d ≤ n) :
    (shallow d value).testBit n = xor (value.testBit n)
      (if d ≤ n-2 then value.testBit (n-3) else false) := by
  have hdm : d-2 ≤ n := by omega
  have hns : 3 ≤ n := by omega
  have hpow : 3 < 2^(n-(d-2)) :=
    Nat.lt_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have threshold : d-1 ≤ n-3 ↔ d ≤ n-2 := by omega
  simp [shallow,upper_bit,hdm,hns,threshold,Nat.testBit_lt_two_pow hpow]

theorem cross_shallow_clears_outer (n value : Nat) (hn : 5 ≤ n) (hole : value.testBit n = true) :
    (shallow (n+1) value).testBit n = false := by
  have h2 : n-(n-1) = 1 := by omega
  have h3 : ¬ n ≤ n-3 := by omega
  have h4 : 3 ≤ n := by omega
  have one : Nat.testBit 3 1 = true := by decide +kernel
  simp [shallow,upper_bit,h2,h3,h4,one,hole]

theorem cross_shallow_projects_to_fringe (n value : Nat) (hn : 5 ≤ n) :
    sameBelow n (shallow (n+1) value) (Nat.xor value (1 <<< (n-1))) := by
  intro j hj
  have hd : n+1-2=n-1 := by omega
  have hs : n+1-1=n := by omega
  have drop : (upper value (n+1-1) <<< 3).testBit j = false := by
    have no : ¬ n ≤ j-3 := by omega
    simp [hs,upper_bit,no]
  have cut : (3 <<< (n+1-2)).testBit j = (1 <<< (n-1)).testBit j := by
    by_cases h : n-1 ≤ j
    · have only : j-(n-1)=0 := by omega
      simp [hd,h,only]
    · simp [hd,h]
  change ((value ^^^ (3 <<< (n+1-2))) ^^^ (upper value (n+1-1) <<< 3)).testBit j =
    (value ^^^ (1 <<< (n-1))).testBit j
  simp only [Nat.testBit_xor,drop,cut,Bool.xor_false]

#print axioms affine_sameBelow
#print axioms shallow_sameBelow
#print axioms active_no_growth_outer
#print axioms active_growth_outer
#print axioms inside_shallow_outer
#print axioms cross_shallow_clears_outer
#print axioms cross_shallow_projects_to_fringe

end Holdout696.PairedClocks.BandExtension
