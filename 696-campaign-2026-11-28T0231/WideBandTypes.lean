import BoundaryFeed

namespace Holdout696.PairedClocks

structure BandRow where
  phase : Nat
  mask : Nat
  fringe : Option Nat
  main : Nat
  rank : Nat
  deriving Inhabited

end Holdout696.PairedClocks
