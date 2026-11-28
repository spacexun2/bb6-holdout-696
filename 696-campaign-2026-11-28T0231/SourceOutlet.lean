import SteadyFeed

namespace Holdout696.PairedClocks

/- The states carry the three cells immediately to the left of the settled
   band. Outside folds can only clear a pair or clear the farthest cell. -/
def waitOutside (v : Nat) : List Nat :=
  (if v.testBit 2 then [v ^^^ 4] else []) ++
  (if v.testBit 2 && v.testBit 1 then [v ^^^ 6]
   else if v.testBit 1 && v.testBit 0 then [v ^^^ 3] else [])

def addWaits (vs : List Nat) : List Nat := (vs ++ vs.flatMap waitOutside).eraseDups

def waitClosure (v : Nat) : List Nat := addWaits (addWaits (addWaits [v]))

def cleanOutside (v : Nat) : Bool := (v &&& (v >>> 1)) == 0

def beforeVisible (vs : List Nat) : List Nat := (vs.flatMap waitClosure).eraseDups.filter cleanOutside

def smallPulse (vs : List Nat) (i : Nat) : List Nat :=
  ((beforeVisible vs).map (fun v => fartherUpdate i v % 8)).eraseDups

theorem waitClosureClosed : ∀ start v out : Fin 8,
    v.val ∈ waitClosure start.val → out.val ∈ waitOutside v.val → out.val ∈ waitClosure start.val := by
  decide +kernel

theorem waitKeepsRange : ∀ v : Fin 8, ∀ n ∈ waitOutside v.val, n < 8 := by decide +kernel

def beforeOutlet : List Nat := (List.range 22).map (fun n => mainAfter n 1034)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem exactlyFourPackedAtOutlet :
    mainAfter 22 1034 = 1025 ∧
    beforeVisible (beforeOutlet.foldl smallPulse [0,4]) = [0] ∧
    pulseGrowth 1033 = 2 ∧ pulsePacket 1033 = 0 := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
theorem partnerHistory :
    (List.range 7).map (fun n => mainAfter n 1025) = [1025,1026,1027,1028,1029,1030,1031] ∧
    holesAtOutlet 1025 46 = [1,4,7,10,11,14,17,20,23,26,32,35,38,41,45] ∧
    firstPair96 (row96 1026).mask = none ∧
    firstPair96 (row96 1027).mask = some 55 ∧
    holesAtOutlet 1027 46 = [11,26,29,41,42,45] ∧
    firstPair96 (row96 1028).mask = some 2 ∧
    firstPair96 (row96 1029).mask = some 27 ∧
    firstPair96 (row96 1030).mask = some 58 ∧
    holesAtOutlet 1030 40 = [2,5,8,11,17,29,32,38,39] ∧
    holesAtOutlet 1031 45 = [11,14,17,26,32,35] := by decide +kernel

/-- The second right clip shifts the known leading hole to `C-1`.
The later holes are read directly from the certified source row. -/
def departedCompanion : Nat :=
  (holesAtOutlet 1031 45).foldl (fun word p => word ||| (1 <<< ((35-p)/3))) (1 <<< 12)

def fullPassWord : Nat → Nat → Nat
  | 0, word => word
  | n+1, word => fullPassWord n (word ^^^ (word <<< 1))

def repairDistances (word : Nat) : Nat × Nat :=
  let degree := word.log2
  let packed := ((List.range (degree+1)).find? (fun k => !(word.testBit (degree-k)))).getD (degree+1)
  let residual := word % (1 <<< (degree+1-packed))
  (packed, degree - residual.log2)

theorem departedCompanionFirstEpisodes :
    holesAtOutlet 1031 46 = [11,14,17,26,32,35,45] ∧
    departedCompanion = 0x11cb ∧
    (List.range 4).map (fun age => repairDistances (fullPassWord age departedCompanion)) =
      [(1,4),(2,4),(1,2),(5,6)] ∧
    ∀ age : Fin 4, 3-age.val < (repairDistances (fullPassWord age.val departedCompanion)).2 := by
  decide +kernel

#print axioms waitClosureClosed
#print axioms exactlyFourPackedAtOutlet
#print axioms partnerHistory
#print axioms departedCompanionFirstEpisodes

end Holdout696.PairedClocks
