prelude

inductive Same {A : Sort u} (a : A) : A → Prop where
  | refl : Same a a

/-- Two proofs of one proposition are equal. -/
theorem proofs_are_equal (p : Prop) (h k : p) : Same h k := Same.refl

/-- A function is what it does with an argument. -/
theorem functions_are_equal (A B : Type) (f : A → B) : Same (fun x => f x) f := Same.refl
