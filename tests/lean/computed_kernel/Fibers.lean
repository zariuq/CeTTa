/- The two indexed propositions are both true. Their inhabitants cannot be exchanged by
conversion. A family which ignores its first argument gives the opposite control. -/
namespace Fibers

inductive Bit where
  | low | high

inductive Tag : Bit → Prop where
  | give (b : Bit) : Tag b

def tagAt (b _ : Bit) : Prop := Tag b
def fixed (_ _ : Bit) : Prop := Tag .low
def base : Bit → Prop := tagAt .low
def aliasLow : Bit := .low

theorem same : ∀ x, base x → tagAt .low x := fun _ h => h
theorem reduced : ∀ x, base x → tagAt aliasLow x := fun _ h => h
theorem ignored : ∀ x, base x → fixed .high x := fun _ h => h
theorem other : ∀ x, base x → tagAt .high x := fun _ _ => Tag.give .high

/- The two indices are proofs of one proposition. Even distinct constructors
   now give definitionally equal fibers. -/
inductive Choice : Prop where
  | left | right

inductive Holds : Choice → Prop where
  | yes (p : Choice) : Holds p

def proofAt (p _ : Choice) : Prop := Holds p
def premise : Choice → Prop := proofAt .left
theorem proofs : ∀ p, premise p → proofAt .right p := fun _ h => h

end Fibers
