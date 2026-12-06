import ProducerTrip

namespace Holdout696.Ancestry

/-- Once a hole has been read, these are the two outward scanning phases
    in which a following gap of at least three can occur. -/
inductive Phase where
  | ordinary
  | token
  deriving DecidableEq, Repr

def nextPhase : Phase → Nat → Phase
  | .ordinary, _ => .ordinary
  | .token, gap => if gap = 3 then .token else .ordinary

def traverse (phase : Phase) (gaps : List Nat) : Phase :=
  gaps.foldl nextPhase phase

theorem ordinary_through_run (gaps : List Nat) :
    traverse .ordinary gaps = .ordinary := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih => exact ih

theorem token_through_run_iff (gaps : List Nat) :
    traverse .token gaps = .token ↔ ∀ gap ∈ gaps, gap = 3 := by
  induction gaps with
  | nil => simp [traverse]
  | cons gap rest ih =>
    by_cases h : gap = 3
    · simp [traverse, nextPhase, h, show
        List.foldl nextPhase .token rest = .token ↔ ∀ g ∈ rest, g = 3 from ih]
    · change traverse (nextPhase .token gap) rest = .token ↔ _
      simp [nextPhase, h, ordinary_through_run]

/-- The second residue run starts in token phase only at hole gap two.
    At gap one it is reached by a fresh ordinary scan after the fold
    and normalization, as in the written geometry argument. -/
def twoRunPhase (seam : Nat) (holes : List Nat) : Phase :=
  traverse (if seam = 2 then .token else .ordinary) holes

theorem two_runs_iff (gap : Nat) (hgap : 3 ≤ gap) (holes : List Nat) :
    twoRunPhase (gap - 3) holes = .token ↔ gap = 5 ∧ ∀ g ∈ holes, g = 3 := by
  have eq : gap - 3 = 2 ↔ gap = 5 := by omega
  simp only [twoRunPhase, eq]
  by_cases h : gap = 5
  · simp [h, token_through_run_iff]
  · simp [h, ordinary_through_run]

/-- Slot differences of an endpoint word, with the outside endpoint bit
    fixed at zero on the right. -/
def holesFrom (previous : Bool) : List Bool → List Bool
  | [] => [previous]
  | b :: rest => (xor previous b) :: holesFrom b rest

def alternatesFrom (previous : Bool) : List Bool → Bool
  | [] => previous
  | b :: rest => (b == !previous) && alternatesFrom b rest

theorem consecutive_holes_iff_alternating (previous : Bool) (w : List Bool) :
    (holesFrom previous w).all id = alternatesFrom previous w := by
  induction w generalizing previous with
  | nil => cases previous <;> rfl
  | cons b w ih =>
    simp only [holesFrom, alternatesFrom, List.all_cons, id_eq, ih]
    cases previous <;> cases b <;> rfl

open TripTransducer

/-- Two adjacent zeros preceded by a token chain are read in D and F.
    This is a raw local statement, with no reachability premise. -/
theorem raw_token_finish (n : Nat) (l tail : List Bool) (p r : Int) :
    ∃ d, run (rightTotal (List.replicate n Atom.token) + 1)
        (atHead .b p r l (inTape (List.replicate n Atom.token) ++ true :: false :: false :: tail)) =
          some d ∧
      d.state = .d ∧ d.right.headD false = false ∧
      ∃ e, step d = some e ∧ e.state = .f ∧ step e = none := by
  rw [run_add, run_atoms]
  refine ⟨_, rfl, rfl, rfl, _, rfl, rfl, rfl⟩

#print axioms ordinary_through_run
#print axioms two_runs_iff
#print axioms consecutive_holes_iff_alternating
#print axioms raw_token_finish

end Holdout696.Ancestry
