import Init

/-! The receiving theory states the claim. Its proof and the two
recursive programs under test come from the sender. -/
noncomputable section

namespace Indexed

inductive Cells (A : Type) : Nat → Type where
  | empty : Cells A Nat.zero
  | push (n : Nat) (x : A) (tail : Cells A n) : Cells A (Nat.succ n)

def map (A B : Type) (f : A → B) (n : Nat) (v : Cells A n) : Cells B n :=
  Cells.rec (motive := fun k _ => Cells B k) (Cells.empty (A := B))
    (fun _ x _ ih => Cells.push _ (f x) ih) v

def length (A : Type) (n : Nat) (v : Cells A n) : Nat :=
  Cells.rec (motive := fun _ _ => Nat) Nat.zero (fun _ _ _ ih => Nat.succ ih) v

def lengthAfterMap : Prop :=
  ∀ (A B : Type) (f : A → B) (n : Nat) (v : Cells A n),
    length B n (map A B f n v) = n

end Indexed
