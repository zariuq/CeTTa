/-! Lets in the constructors of inductive blocks. -/

/-- In the domain of a field, also one that a later field depends on. -/
structure Both (α : Type) where
  a : α
  p : let x := a; x = x
  f : let β := α; (y : β) → β
  q : f a = f a

/-- A field with a default value, whose annotation is dropped in the recursor. -/
class Order (α : Type) where
  le : α → α → Prop
  refl : let r := le; ∀ x : α, r x x
  eq : Prop := let r := le; ∀ x y, r x y → x = y

/-- In an index, in the domain of a function into the type, and in a nested occurrence. -/
inductive Indexed : Nat → Type
  | zero (n : Nat) : Indexed (let m := n; m)
  | sup (f : (y : let t := Nat; t) → Indexed y) (x : let k := 1; Fin k) : Indexed 0
  | all (xs : List (let k := 2; Indexed k)) : Indexed 1

/- Two types at once. -/
mutual
inductive Left : Type
  | nil : Left
  | next (x : let n := 3; Fin n) (r : Right) : Left
inductive Right : Type
  | next (l : Left) (h : let y := 2; y = y) : Right
end

/-! Lets in definitions, whose claims need variables that the value, or only its type, mentions. -/

axiom A : Type
axiom a : A
axiom pair : A → A → A
def Same : A → Type := fun _ => A

/-- The type of the let mentions a variable that its value does not. -/
noncomputable def by_type : A → A := fun x => let y : Same x := a; y
/-- The type of the variable y mentions x. -/
noncomputable def by_variable : (x : A) → Same x → A := fun _ y => let z : A := y; z
/-- The value mentions two variables. -/
noncomputable def by_both : A → A → A := fun x y => let z := pair x y; z
