/-! Inductive blocks whose proofs `lean_kernel_blocks.metta` changes. -/

axiom A : Type
axiom a : A
axiom b : A
axiom P : Prop

/-- Names for sorts. -/
def Kind : Type 1 := Type
def Kind2 : Type 2 := Type 1

inductive Many (α : Type) : Type
  | none : Many α
  | more (x : α) (xs : Many α) : Many α

/-- One parameter, one index, a nested occurrence, a function into the type, data and a proof. -/
inductive Tree (α : Type) : A → Type
  | node (i : A) (x : α) (kids : Many (Tree α a)) (f : (y : A) → Tree α y) (h : P) : Tree α i

/-- The domain of the parameter is written otherwise in the type and in the constructor. -/
class Out (α : outParam Type) : Type where
  content : α

/- Two types at once, with a parameter. -/
mutual
inductive Even (α : Type) : Type
  | zero : Even α
  | next (x : α) (n : Odd α) : Even α
inductive Odd (α : Type) : Type
  | next (n : Even α) : Odd α
end

axiom Rel : (α : Type) → α → α → Prop

/-- Lets in the types of the fields. -/
inductive Held (α : Type) : Type
  | mk (x : α) (h : let y := x; Rel α y y) (f : let β := α; (z : β) → β) : Held α
