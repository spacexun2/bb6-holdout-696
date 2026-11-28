namespace T130046

inductive State where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

open State

/-- The original table. The Boolean in the middle is true for an outward
move, i.e. a move physically left. -/
def rule : State → Bool → Option (Bool × Bool × State)
  | A, false => some (true, false, B)
  | A, true  => some (false, false, A)
  | B, b     => some (!b, false, C)
  | C, false => some (true, true, D)
  | C, true  => some (false, true, E)
  | D, false => some (true, false, A)
  | D, true  => some (true, true, C)
  | E, false => some (true, true, C)
  | E, true  => some (false, true, F)
  | F, false => some (false, true, C)
  | F, true  => none

def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- Check exactly one tile call. Crossing the left edge consumes an
explicit reply. At the right edge, every listed reply must have been used. -/
def tile :
    Nat → List Bool → Nat → State → List State →
    Option (State × List Bool × List State)
  | 0, _, _, _, _ => none
  | n+1, word, p, q, replies => do
    let b ← word[p]?
    let (write, outward, state) ← rule q b
    let written := word.set p write
    if outward then
      if p+1 == word.length then
        match replies with
        | [] => none
        | reply :: rest => do
          let (ret, out, calls) ← tile n written p reply rest
          some (ret, out, state :: calls)
      else tile n written (p+1) state replies
    else if p == 0 then
      if replies.isEmpty then some (state, written, []) else none
    else tile n written (p-1) state replies

theorem primitiveTiles :
    tile 1 (bits "00") 0 D [] = some (A, bits "10", []) ∧
    tile 4 (bits "10") 0 D [A] = some (A, bits "00", [D]) ∧
    tile 6 (bits "10") 0 D [C,C,A] = some (A, bits "00", [D,E,D]) ∧
    tile 8 (bits "1100") 0 D [A] = some (C, bits "0100", [D]) ∧
    tile 10 (bits "1100") 0 D [C,C,A] = some (C, bits "0100", [D,E,D]) ∧
    tile 8 (bits "0100") 0 E [A] = some (C, bits "0100", [D]) ∧
    tile 10 (bits "0100") 0 E [C,C,A] = some (C, bits "0100", [D,E,D]) ∧
    tile 1 (bits "0100") 0 D [] = some (A, bits "1100", []) ∧
    tile 3 (bits "00") 0 C [] = some (A, bits "01", []) ∧
    tile 4 (bits "01") 0 C [A] = some (A, bits "00", [C]) ∧
    tile 9 (bits "01") 0 C [B,B] = some (A, bits "01", [C,C]) ∧
    tile 4 (bits "10") 0 C [A] = some (B, bits "10", [C]) ∧
    tile 6 (bits "10") 0 C [B] = some (A, bits "01", [C]) ∧
    tile 24 (bits "1100") 0 C [A,A,A] = some (A, bits "0110", [D,C,C]) ∧
    tile 26 (bits "1100") 0 C [C,C,A,A,A] = some (A, bits "0110", [D,E,D,C,C]) ∧
    tile 17 (bits "1100") 0 C [A,B] = some (A, bits "0001", [D,C]) ∧
    tile 19 (bits "1100") 0 C [C,C,A,B] = some (A, bits "0001", [D,E,D,C]) ∧
    tile 17 (bits "0110") 0 C [A,A] = some (A, bits "0110", [C,C]) ∧
    tile 3 (bits "0001") 0 C [] = some (A, bits "0101", []) ∧
    tile 13 (bits "0101") 0 C [B,B] = some (A, bits "0001", [C,C]) := by
  repeat' first | rfl | constructor

def getBit : List Bool → Bool
  | [] => false
  | b :: _ => b

-- Pairs are outward side, then current cell and right side.
structure Config where
  state : State
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def step (c : Config) : Option Config := do
  let (b, outward, state) ← rule c.state (getBit c.right)
  if outward then
    some ⟨state, c.left.drop 1, getBit c.left :: b :: c.right.drop 1⟩
  else some ⟨state, b :: c.left, c.right.drop 1⟩

def run : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c => (step c).bind (run n)

theorem blankAnchor :
    run 29 ⟨A, [], []⟩ = some ⟨A, bits "01100001", []⟩ := by rfl

#print axioms primitiveTiles
#print axioms blankAnchor

end T130046
