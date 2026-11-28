import SteadyFeed

namespace Holdout696.PairedClocks

/-- A scalar XOR recurrence doubles an eventual period of its prescribed input
    at most. The drive is given independently of the state. -/
theorem scalarDouble (cell drive : Nat → Bool) (start period : Nat)
    (rule : ∀ t, start ≤ t → cell (t+1) = xor (cell t) (drive t))
    (periodic : ∀ t, start ≤ t → drive (t+period) = drive t) :
    ∀ t, start ≤ t → cell (t+period+period) = cell t := by
  have constant (t : Nat) (ht : start ≤ t) (k : Nat) :
      xor (cell (t+k+period)) (cell (t+k)) = xor (cell (t+period)) (cell t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have shift : t+(k+1)+period = (t+k+period)+1 := by omega
      rw [shift,rule (t+k+period) (by omega), ← Nat.add_assoc,
        rule (t+k) (by omega),periodic (t+k) (by omega),← ih]
      cases cell (t+k+period) <;> cases cell (t+k) <;> cases drive (t+k) <;> decide
  intro t ht
  have same := constant t ht period
  cases x : cell (t+period+period) <;> cases y : cell (t+period) <;>
    cases z : cell t <;> simp_all

/-- Composition of a prescribed column's read/hold/write maps. -/
def sweepColumn (pulse : Nat → Bool → Bool) (t : Nat) : Nat → Bool → Bool
  | 0, b => b
  | k+1, b => pulse (t+k) (sweepColumn pulse t k b)

theorem sweepOfColumn (pulse : Nat → Bool → Bool) (cell : Nat → Bool)
    (start t : Nat) (ht : start ≤ t) (rule : ∀ j, start ≤ j → cell (j+1) = pulse j (cell j)) :
    ∀ k, sweepColumn pulse t k (cell t) = cell (t+k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweepColumn,ih,← Nat.add_assoc,rule (t+k) (by omega)]

theorem sweepRepeat (pulse : Nat → Bool → Bool) (start t period : Nat) (ht : start ≤ t)
    (periodic : ∀ j, start ≤ j → pulse (j+period) = pulse j) :
    ∀ (k : Nat) (b : Bool), sweepColumn pulse (t+period) k b = sweepColumn pulse t k b := by
  intro k b
  induction k with
  | zero => rfl
  | succ k ih =>
    have ord : t+period+k = t+k+period := by omega
    rw [sweepColumn,sweepColumn,ord,periodic (t+k) (by omega),ih]

theorem boolThirdIsFirst (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b := by
  cases b <;> cases p : f false <;> cases q : f true <;> simp_all

/-- Even with holds or constant boundary resets, a prescribed periodic
    Boolean update map has eventual period at most twice the forcing period.
    There may be one forcing period of transient. -/
theorem maskedColumnDouble (pulse : Nat → Bool → Bool) (cell : Nat → Bool)
    (start period : Nat)
    (rule : ∀ t, start ≤ t → cell (t+1) = pulse t (cell t))
    (periodic : ∀ t, start ≤ t → pulse (t+period) = pulse t) :
    ∀ t, start ≤ t → cell (t+period+period+period) = cell (t+period) := by
  intro t ht
  let periodMap := fun b => sweepColumn pulse t period b
  have first : cell (t+period) = periodMap (cell t) :=
    (sweepOfColumn pulse cell start t ht rule period).symm
  have second : cell (t+period+period) = periodMap (cell (t+period)) := by
    rw [← sweepOfColumn pulse cell start (t+period) (by omega) rule period,
      sweepRepeat pulse start t period ht periodic]
  have third : cell (t+period+period+period) = periodMap (cell (t+period+period)) := by
    rw [← sweepOfColumn pulse cell start (t+period+period) (by omega) rule period,
      sweepRepeat pulse start (t+period) period (by omega) periodic,
      sweepRepeat pulse start t period ht periodic]
  rw [third,second,first]
  exact boolThirdIsFirst periodMap (cell t)

open Holdout696 Holdout696.Wide

def physicalBand (row : Nat) : List Bool :=
  ((List.range 96).map fun j => !((row96 row).mask.testBit (95-j))) ++
    selected121 (row96 row).phase

def privatePreColumn (extra : Bool) : Config :=
  let leftWord := (List.range 82).map (fun j =>
    !(j == 0 || j == 77 || j == 78 || (extra && j == 76)))
  ⟨[], leftWord ++ physicalBand 1034, .a, -82, 216⟩

def physicalBit (config : Config) (position : Int) : Bool :=
  config.right.getD (position-config.head).toNat false

def bandWord (config : Config) : List Bool :=
  (List.range 217).map (fun j => physicalBit config (Int.ofNat j))

theorem sameSourceDifferentOuterUpdate :
    let p := privatePreColumn false
    let q := privatePreColumn true
    let pBefore := (run 308 p).getD p
    let qBefore := (run 304 q).getD q
    let pAfter := (run 737 p).getD p
    let qAfter := (run 727 q).getD q
    bandWord p = physicalBand 1034 ∧ bandWord q = physicalBand 1034 ∧
    pBefore.head = -84 ∧ qBefore.head = -84 ∧
    bandWord pBefore = bandWord qBefore ∧
    physicalBit pBefore (-4) = true ∧ physicalBit qBefore (-4) = false ∧
    pAfter.head = -85 ∧ qAfter.head = -85 ∧
    bandWord pAfter = physicalBand 1035 ∧ bandWord qAfter = physicalBand 1035 := by
  decide +kernel

open BandExtension

/-- An agreement gain on genuine consecutive stroboscopic words would
    suffice for an eventually stationary prefix at every fixed depth. -/
theorem growingAgreementGivesStability (profile : Nat → Nat) (firstWidth : Nat)
    (initial : sameBelow firstWidth (profile 0) (profile 1))
    (gain : ∀ cycle depth, firstWidth ≤ depth →
      sameBelow depth (profile cycle) (profile (cycle+1)) →
      sameBelow (depth+3) (profile (cycle+1)) (profile (cycle+2))) :
    ∀ depth, ∃ settled, ∀ later, settled ≤ later →
      sameBelow depth (profile settled) (profile later) := by
  have advancing : ∀ cycle, sameBelow (firstWidth+3*cycle) (profile cycle) (profile (cycle+1)) := by
    intro cycle
    induction cycle with
    | zero => simpa using initial
    | succ cycle ih =>
      have hs := gain cycle (firstWidth+3*cycle) (by omega) ih
      have arithmetic : firstWidth+3*(cycle+1) = firstWidth+3*cycle+3 := by omega
      rw [arithmetic]
      exact hs
  intro depth
  refine ⟨depth,?_⟩
  intro later reached bit inRange
  have compare (k : Nat) : (profile (depth+k)).testBit bit = (profile depth).testBit bit := by
    induction k with
    | zero => simp
    | succ k ih =>
      have link := (advancing (depth+k)) bit (by omega)
      exact link.symm.trans ih
  have ident : depth+(later-depth) = later := by omega
  simpa [ident,eq_comm] using compare (later-depth)

def canonicalEntryTrace (width : Nat) : Nat → Nat → Nat × Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, active, s =>
    if !oriented96 s.1 s.2 then none
    else if active = 0 && s.1 = 5 && (firstPair96 s.2).isNone then some s.2
    else
      let after := primary96 s
      let count := if (firstPair96 s.2).isNone then active-1 else active
      canonicalEntryTrace width fuel count (after.1,after.2 % (2^width))

theorem orientationAndEntryAloneGiveNoGain :
    firstPair96 0x88802 = none ∧ firstPair96 0x888802 = none ∧
    canonicalEntryTrace 26 350 14 (5,0x88802) = some 0x820090 ∧
    canonicalEntryTrace 26 350 14 (5,0x888802) = some 0x20090 ∧
    (0x88802 : Nat) % 2^23 = (0x888802 : Nat) % 2^23 ∧
    (0x820090 : Nat) % 2^24 ≠ (0x20090 : Nat) % 2^24 := by
  decide +kernel

#print axioms scalarDouble
#print axioms maskedColumnDouble
#print axioms sameSourceDifferentOuterUpdate
#print axioms growingAgreementGivesStability
#print axioms orientationAndEntryAloneGiveNoGain

end Holdout696.PairedClocks
