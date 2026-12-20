/-! Blocks whose occurrences are nested in other types, and indices that need earlier fields.
Everything here is accepted. -/

axiom A : Type
axiom a : A
axiom g : A → A → A

inductive Row.{u} (α : Type u) : Type u
  | none : Row α
  | more (x : α) (xs : Row α) : Row α

inductive Two.{u, v} (α : Type u) (β : Type v) : Type (max u v)
  | mk (a : α) (b : β) : Two α β

/-- A container in a container, and two different ones. -/
inductive Rose : Type
  | mk (xs : Row (Row Rose)) (y : Two Rose (Row Rose)) : Rose

/-- The container is taken at the parameter of the block, too. -/
inductive Marked (α : Type) : Type
  | mk (x : Two α (Marked α)) : Marked α

/-- A container with a constructor that needs another one. -/
inductive Bush (α : Type) : Type
  | mk (x : α) (kids : Row α) : Bush α
inductive Wood : Type
  | mk (b : Bush Wood) : Wood

/- A container that is one of two types. -/
mutual
inductive Odds (α : Type) : Type
  | next (x : α) (r : Evens α) : Odds α
inductive Evens (α : Type) : Type
  | nil : Evens α
  | next (x : α) (r : Odds α) : Evens α
end
inductive Zipped : Type
  | mk (o : Odds Zipped) : Zipped

/-- A container at the level of the block. -/
inductive Big.{u} (α : Type u) : Type u
  | leaf (x : α) : Big α
  | node (kids : Row (Big α)) : Big α

/-- The index of the function's type needs an earlier field and the argument of the function. -/
inductive Walk : A → Type
  | start : Walk a
  | step (x : A) (f : (y : A) → Walk (g x y)) : Walk x

/-- A proposition nested in another one. -/
inductive Conj (a b : Prop) : Prop
  | intro (l : a) (r : b) : Conj a b
inductive Chain (p : Prop) : Prop
  | stop (h : p) : Chain p
  | both (h : Conj (Chain p) p) : Chain p

/-- A function into the type behind a definition. Lean calls the type recursive, but not reflexive,
since it looks at the domain as it is written. -/
def Behind (α : Type) : Type := α
inductive Cast : Type
  | stop : Cast
  | mk (f : Behind (A → Cast)) : Cast

/-- The other way round: the domain mentions the type as it is written, but is read as `A`. Lean
calls the type recursive. -/
def First (α _β : Type) : Type := α
inductive Shadow : Type
  | mk (x : First A Shadow) : Shadow
