import ProducerGuard

namespace Holdout696.Ancestry

/-- Push one available block through a streaming cascade, keeping each
    stage's pending mode. This does not flush at end of input. -/
def pipe : List Mode → List Bool → Option (List Mode × List Bool)
  | [], w => some ([], w)
  | m :: ms, w => do
    let (q, produced) ← readWord m w
    let (qs, out) ← pipe ms produced
    pure (q :: qs, out)

def pipeWord (m : List Mode) : List Bool → Option (List Mode × List Bool)
  | [] => some (m, [])
  | b :: w => do
    let (n, out) ← pipe m [b]
    let (last, rest) ← pipeWord n w
    pure (last, out ++ rest)

theorem pump_ones (m : List Mode) (once : pipe m [true] = some (m, [true])) (n : Nat) :
    pipeWord m (List.replicate n true) = some (m, List.replicate n true) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pipeWord, once, ih]

private def bits (s : String) : List Bool := s.toList.map (· == '1')

def lead30 : List Bool := bits "0101110101011001010110111101110010111101111011100111"
def start30 : List Mode := List.replicate 30 (.boundary false)

def pumpState30 : List Mode :=
  ((pipeWord start30 lead30).getD ([], [])).1

theorem prefix30 :
    pipeWord start30 lead30 = some (pumpState30, List.replicate 82 true) := by
  decide +kernel

theorem cycle30 : pipe pumpState30 [true] = some (pumpState30, [true]) := by
  decide +kernel

theorem all_insertions30 (n : Nat) :
    pipeWord pumpState30 (List.replicate n true) =
      some (pumpState30, List.replicate n true) :=
  pump_ones _ cycle30 n

#print axioms prefix30
#print axioms all_insertions30

end Holdout696.Ancestry
