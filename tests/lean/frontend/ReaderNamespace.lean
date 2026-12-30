namespace Quot

inductive Label where
  | low
  | high

def flip : Label → Label
  | .low => .high
  | .high => .low

theorem flip_low : flip .low = .high := rfl

end Quot

-- A genuine quotient in the same file still installs its descriptors.
def readerClass (n : Nat) := Quot.mk (@Eq Nat) n

def readClass : Quot (@Eq Nat) → Nat :=
  Quot.lift id (fun _ _ h => h)

theorem readClass_roundtrip (n : Nat) : readClass (readerClass n) = n := rfl
