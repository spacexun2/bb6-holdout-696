import Lean

namespace Pascal58953

/-- Parity written after each symbol from an initial parity. -/
def integrate (p : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (p != b) :: integrate (p != b) bs

/-- Input symbols reconstructed from consecutive parities. -/
def differences (p : Bool) : List Bool → List Bool
  | [] => []
  | q :: qs => (p != q) :: differences q qs

theorem integrateDifferences (p : Bool) (states : List Bool) :
    integrate p (differences p states) = states := by
  induction states generalizing p with
  | nil => rfl
  | cons q qs ih =>
    cases p <;> cases q <;> simp [integrate,differences,ih]

/-- Output states during an uninterrupted right scan. A one may not
follow a one, since that would mean that odd parity met a zero. -/
inductive Passing : Bool → List Bool → Prop
  | nil (p : Bool) : Passing p []
  | cons {p q qs} (localOk : p && q = false) (rest : Passing q qs) :
      Passing p (q :: qs)

def uninterrupted (p : Bool) : List Bool → Option (List Bool)
  | [] => some []
  | x :: xs =>
    let q := p != x
    if p && q then none else (uninterrupted q xs).map (q :: ·)

theorem recreatePath {p states} (pass : Passing p states) :
    uninterrupted p (differences p states) = some states := by
  induction pass with
  | nil => rfl
  | @cons p q qs localOk rest tail =>
    cases p <;> cases q <;> simp_all [differences, uninterrupted]

/-- The left scan consumes the near zone nearest-first. The right scan
reverses its output and sees one added zero from the plain left end. -/
def growthOutput (near : List Bool) : Option (List Bool) :=
  (uninterrupted false (false :: (integrate true near).reverse)).map List.reverse

def inverseNear (desired : List Bool) : List Bool :=
  differences true ((differences false desired.reverse).tail.reverse)

theorem recreateGrowthImage {desired : List Bool}
    (leftEnd : desired.reverse.head? = some false)
    (legal : Passing false desired.reverse) :
    growthOutput (inverseNear desired) = some desired := by
  have parity := integrateDifferences true ((differences false desired.reverse).tail.reverse)
  have recreated := recreatePath legal
  have first : false :: (differences false desired.reverse).tail =
      differences false desired.reverse := by
    cases h : desired.reverse with
    | nil => simp [h] at leftEnd
    | cons b bs =>
      have hb : b=false := by simpa [h] using leftEnd
      subst b
      simp [differences]
  simp only [growthOutput,inverseNear,parity,List.reverse_reverse]
  rw [first,recreated]
  simp

def letters (s : String) : List Bool :=
  s.toList.map (· == '1')

def ordinaryOutput (near : List Bool) : Option (List Bool) :=
  (uninterrupted false (false :: (integrate true near).reverse ++ [true])).map List.reverse

theorem concreteBirthImages :
    ordinaryOutput (letters "00101010001000000010") =
      some (letters "1010001000001010101000") ∧
    ordinaryOutput (letters "00101010100010100010") =
      some (letters "1010001000101000101000") ∧
    growthOutput (letters "1010001000001010101000") =
      some (letters "00010100000001000100000") ∧
    growthOutput (letters "1010001000101000101000") =
      some (letters "00010100000100000100000") := by decide +kernel

#print axioms integrateDifferences
#print axioms recreateGrowthImage
#print axioms concreteBirthImages

end Pascal58953
