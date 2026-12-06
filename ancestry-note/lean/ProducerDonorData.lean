import WideFast

namespace Holdout696.Ancestry
open Wide

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def old244 : List Bool := [false, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true,
    true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true,
    true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true,
    false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true,
    false, true, true, true, true, true, true, false, true, false, true, true, true, true]
def new244 : List Bool := [true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false,
    true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true,
    true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false,
    true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, false, true,
    true, true, false, true, true, false, true, true, true, false, true, true, true, true]

def at0 : Inside := ⟨[], old244, .a, 243⟩

def at1 : Inside := ⟨[false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false,
    false, true, true, false, true, true, false, false, false, false, true], [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true,
    true, true, true], .b, 243⟩

def at2 : Inside := ⟨[false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false,
    false, false, false, false, true, true, false, true, true, false, false, false, false, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false,
    true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false,
    true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false,
    true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true], .d, 243⟩

def at3 : Inside := ⟨[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false,
    false, false, false, true, true, false, true, true, false, false, false, false, true], [false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
    false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true,
    true], .a, 243⟩

def at4 : Inside := ⟨[false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false,
    false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false,
    true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, true], [true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true,
    true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true,
    true, false, true, true, true, true, true, true, false, true, false, true, true, true, true], .b, 243⟩

def at5 : Inside := ⟨[false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true,
    false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false,
    false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false,
    false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false,
    false, false, false, true], [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true,
    true, true, true, false, true, false, true, true, true, true], .d, 243⟩

def at6 : Inside := ⟨[true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false,
    false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true,
    false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false,
    true, true, false, false, false, false, true], [true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true,
    false, true, false, true, true, true, true], .a, 243⟩

def at7 : Inside := ⟨[false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false,
    false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true,
    true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false,
    false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false,
    true, true, false, true, true, false, false, false, false, true], [true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true,
    true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false,
    true, true, true, true], .b, 243⟩

def at8 : Inside := ⟨[false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true,
    false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, true,
    false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true,
    false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true,
    true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false,
    true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, true], [true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true], .d, 243⟩

def at9 : Inside := ⟨[false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, false, false, false,
    false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false,
    false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true,
    false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false,
    true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true,
    true, false, true, true, false, false, false, false, true], [false, false, true, true, true, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true,
    true, true, false, true, true, true, true], .e, 245⟩

def at10 : Inside := ⟨[false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false,
    true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false,
    false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false,
    true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, false,
    false, false, false, false, true, true, false, true, true, false, false, false, false, true], [false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true,
    false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, false,
    true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true,
    true, true], .e, 245⟩

def at11 : Inside := ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, true, true, false,
    true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, true], [true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true,
    true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, false, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true,
    true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true], .e, 245⟩

def at12 : Inside := ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false,
    true], [true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false,
    true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true,
    true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true,
    false, true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true, false,
    true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, false,
    true, true, true, false, true, true, false, true, true, true, false, true, true, true, true], .e, 245⟩

def donorExit : Exit := ⟨[false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true,
    false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true,
    true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true,
    true, false, true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true,
    false, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true], .a, 245⟩

end Holdout696.Ancestry
