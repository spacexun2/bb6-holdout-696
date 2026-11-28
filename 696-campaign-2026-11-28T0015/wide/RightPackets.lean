import Oriented121

namespace Holdout696.Wide

def outputPacket (q : State) (w : List Bool) : Option (State × List Bool) :=
  (scan 500 (cursor121 q w)).bind fun (_,_,res) =>
    match res with
    | .finish e => some (e.state, e.suffix.take (e.rightRecord-120))
    | .stopped _ => none

def exitStates : List State :=
  [.e,.c,.e,.e,.c,.b,.e,.e,.b,.e,.b,.b,.b,.e,.e,.c,.e,.c,.c]

def packet121 (i : Nat) (q : State) : State × List Bool :=
  if i = 4 ∧ q = .a then
    (.a,[false,true])
  else if i = 3 ∨ i = 6 ∨ i = 18 then
    (exitStates.getD i .a,[true,true])
  else
    (exitStates.getD i .a,[])

def checksPacket (i : Nat) (q : State) : Prop :=
  admitted121 q (selected121 i) = true →
    outputPacket q (selected121 i) = some (packet121 i q)

instance (i : Nat) (q : State) : Decidable (checksPacket i q) := by
  unfold checksPacket
  infer_instance

def packetRow (i : Nat) : Prop :=
  checksPacket i .a ∧ checksPacket i .b ∧ checksPacket i .d

instance (i : Nat) : Decidable (packetRow i) := by unfold packetRow; infer_instance

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem pack0 : ∀ i : Fin 5, packetRow i.val := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem pack5 : ∀ i : Fin 5, packetRow (5+i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem pack10 : ∀ i : Fin 5, packetRow (10+i.val) := by decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
private theorem pack15 : ∀ i : Fin 4, packetRow (15+i.val) := by decide +kernel

theorem packet_table (i : Nat) (hi : i < 19) : packetRow i := by
  by_cases h5 : i < 5
  · exact pack0 ⟨i,h5⟩
  by_cases h10 : i < 10
  · have h : 5+(i-5)=i := by omega
    simpa only [h] using pack5 ⟨i-5,by omega⟩
  by_cases h15 : i < 15
  · have h : 10+(i-10)=i := by omega
    simpa only [h] using pack10 ⟨i-10,by omega⟩
  have h : 15+(i-15)=i := by omega
  simpa only [h] using pack15 ⟨i-15,by omega⟩

theorem recurrent_packet (i : Nat) (h : 5 ≤ i) (q : State) :
    packet121 i q =
      (exitStates.getD i .a, if recurrentGrowth i = 2 then [true,true] else []) := by
  have h4 : i ≠ 4 := by omega
  have h3 : i ≠ 3 := by omega
  by_cases h6 : i = 6 <;> by_cases h18 : i = 18 <;>
    simp [packet121,recurrentGrowth,h4,h3,h6,h18]

#print axioms packet_table
#print axioms recurrent_packet

end Holdout696.Wide

