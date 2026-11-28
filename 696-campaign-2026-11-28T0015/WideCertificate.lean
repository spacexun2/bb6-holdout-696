import WideFast

namespace Holdout696.Wide

inductive Edge where
  | go (next growth : Nat)
  | fail (steps offset : Nat)
  deriving DecidableEq, Repr

structure Row where
  word : String
  entries : List Edge

/-- A balanced tree keeps certificate lookups independent of list position. -/
inductive Table where
  | leaf (row : Row)
  | fork (leftSize : Nat) (left right : Table)

def Table.read (t : Table) (i : Nat) : Row :=
  match t with
  | .leaf r => r
  | .fork leftSize l r => if i < leftSize then l.read i else r.read (i - leftSize)

def stateCode : State → Nat
  | .a => 0
  | .b => 1
  | .d => 2
  | .f => 3
  | _ => 4

def word (t : Table) (i : Nat) : List Bool := bits (t.read i).word

def edge (t : Table) (q : State) (i : Nat) : Edge :=
  (t.read i).entries.getD (stateCode q) (.fail 0 119)

def physicalInside (q : State) (w : List Bool) : Inside := ⟨[], w, q, 118⟩

def effective (q : State) (w : List Bool) : State :=
  if q = .a ∧ w.headD false = true then .d else q

def model (q : State) (w : List Bool) : Cursor :=
  ⟨0, physicalInside (effective q w) w⟩

inductive Report where
  | exit (newWindow : List Bool) (high suffixLen : Nat)
  | halt (steps offset : Nat)
  deriving DecidableEq

def result (q : State) (w : List Bool) : Option Report :=
  (scan 500 (model q w)).bind fun (n, seen, r) =>
    if seen then none else
      some (match r with
      | .finish e => .exit (e.suffix.drop (e.rightRecord - 118)) e.rightRecord e.suffix.length
      | .stopped i => .halt n i.passed.length)

def edgeCorrect (t : Table) (i : Nat) (q : State) : Edge → Prop
  | .go j growth => j < 510 ∧ (growth = 0 ∨ growth = 2) ∧
      result q (word t i) = some (.exit (word t j) (118+growth) (119+growth))
  | .fail n p => p ≤ 12 ∧ result q (word t i) = some (.halt n p)

instance (t : Table) (i : Nat) (q : State) (e : Edge) : Decidable (edgeCorrect t i q e) := by
  cases e <;> unfold edgeCorrect <;> infer_instance

def rowCorrect (t : Table) (i : Nat) : Prop :=
  (word t i).length = 119 ∧
  edgeCorrect t i .b (edge t .b i) ∧ edgeCorrect t i .d (edge t .d i) ∧
  edgeCorrect t i .f (edge t .f i) ∧
  (if (word t i).headD false then edge t .a i = edge t .d i
    else edgeCorrect t i .a (edge t .a i))

instance (t : Table) (i : Nat) : Decidable (rowCorrect t i) := by
  unfold rowCorrect
  infer_instance

theorem guards_a {t : Table} {i : Nat} (h : rowCorrect t i) :
    edgeCorrect t i .a (edge t .a i) := by
  unfold rowCorrect at h
  cases hb : (word t i).headD false with
  | false =>
    have hlast := h.2.2.2.2
    rw [hb] at hlast
    exact hlast
  | true =>
    have he : edge t .a i = edge t .d i := by
      have hlast := h.2.2.2.2
      rw [hb] at hlast
      exact hlast
    have heff : effective .a (word t i) = .d := by unfold effective; rw [hb]; simp
    have hr : result .a (word t i) = result .d (word t i) := by
      unfold result model
      rw [heff]
      rfl
    rw [he]
    have hd := h.2.2.1
    cases he' : edge t .d i <;> simpa [he', edgeCorrect, hr] using hd

#print axioms guards_a

end Holdout696.Wide

