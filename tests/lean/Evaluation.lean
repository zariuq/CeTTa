import Init

namespace Evaluation

def forward (f : Nat → Nat → Nat) := f

theorem returnsFunction (a b : Nat) :
    forward (fun x _ => x) a b = a := rfl

def ops : (Nat → Nat → Nat) × Unit := (Nat.sub, ())

theorem storedOperation : Nat.beq (ops.1 65543 65536) 7 = true := rfl

theorem emptyBytes : String.toByteArray "" = ByteArray.empty := rfl

def keep (n : Nat) := n

theorem commonOffset (n _m : Nat) :
    Nat.add (keep n) 1000000000 = Nat.add n 1000000000 := rfl

end Evaluation
