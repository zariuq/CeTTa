prelude
universe u

inductive Label : Type where
  | leaf : Label

def forget (_ : Type u) : Type := Label

-- A field may erase an occurrence with the original parameters and levels.
inductive Tree (α : Type) : Type where
  | branch : forget (Tree α) → Tree α

inductive Branch : Type u where
  | label : forget Branch → Branch
