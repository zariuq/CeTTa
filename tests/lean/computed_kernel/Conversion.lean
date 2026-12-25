/-! Each theorem takes a statement to one that is the same by one rule of Lean's logic, and its proof is
the hypothesis. The proposition before it has the same hypotheses and another conclusion, which is not
the same as the hypothesis. `lean_computed_kernel.metta` checks three things: this file; the file with one
of these propositions in the place of the theorem's; and the file by a definition of the logic without
the rule. -/
namespace Conversion
set_option linter.unusedVariables false

inductive Two | a | b
inductive One | only
structure Both (A B : Type) where
  left : A
  right : B
def itself {A : Type} (x : A) : A := x
def Trivial.{u} : Prop := ∀ (A : Sort u) (P : A → Prop) (x : A), P x → P x

/- A function at an argument. -/
def not_by_function : Prop := ∀ {A : Type} (P : A → Prop) (x y : A) (h : P ((fun z => z) x)), P y
theorem by_function {A : Type} (P : A → Prop) (x y : A) (h : P ((fun z => z) x)) : P x := h

/- A definition and its value. -/
def not_by_definition : Prop := ∀ {A : Type} (P : A → Prop) (x y : A) (h : P (itself x)), P y
theorem by_definition {A : Type} (P : A → Prop) (x y : A) (h : P (itself x)) : P x := h

/- A local definition. -/
def not_by_let : Prop := ∀ {A : Type} (P : A → Prop) (x y : A) (h : let z := x; P z), P y
theorem by_let {A : Type} (P : A → Prop) (x y : A) (h : let z := x; P z) : P x := h

/- A function, and the function that applies it. -/
def not_by_eta : Prop := ∀ {A : Type} (P : (A → A) → Prop) (f g : A → A) (h : P (fun z => f z)), P g
theorem by_eta {A : Type} (P : (A → A) → Prop) (f g : A → A) (h : P (fun z => f z)) : P f := h

/- A recursor at a constructor. -/
def not_by_recursor : Prop := ∀ (P : Two → Prop) (h : P (Two.rec (motive := fun _ => Two) .b .a .a)), P .a
theorem by_recursor (P : Two → Prop) (h : P (Two.rec (motive := fun _ => Two) .b .a .a)) : P .b := h

/- A projection of a constructor. -/
def not_by_projection : Prop := ∀ {A : Type} (P : A → Prop) (x y : A) (h : P (Both.mk x y).1), P y
theorem by_projection {A : Type} (P : A → Prop) (x y : A) (h : P (Both.mk x y).1) : P x := h

/- A value of a structure, and the value with its parts. -/
def not_by_parts : Prop := ∀ {A B : Type} (P : Both A B → Prop) (x y : Both A B) (h : P ⟨x.1, x.2⟩), P y
theorem by_parts {A B : Type} (P : Both A B → Prop) (x y : Both A B) (h : P ⟨x.1, x.2⟩) : P x := h

/- Two values of a type that has only one, and two of a type that has two. -/
def not_by_one_value : Prop := ∀ (P : One → Two → Prop) (x y : One) (s t : Two) (h : P x s), P y t
theorem by_one_value (P : One → Two → Prop) (x y : One) (s t : Two) (h : P x s) : P y s := h

/- Two proofs of a proposition, and two values of a type. -/
def not_by_proposition : Prop := ∀ {A : Prop} {B : Type} (P : A → B → Prop) (x y : A) (s t : B) (h : P x s), P y t
theorem by_proposition {A : Prop} {B : Type} (P : A → B → Prop) (x y : A) (s t : B) (h : P x s) : P y s := h

/- The recursor of equality at a proof that x equals x, and at a proof that x equals y. -/
def not_by_equation : Prop := ∀ {A : Type} (P : Two → Two → Prop) (x y : A) (e : x = x) (d : x = y)
  (h : P (Eq.rec (motive := fun _ _ => Two) .a e) (Eq.rec (motive := fun _ _ => Two) .a d)), P .a .a
theorem by_equation {A : Type} (P : Two → Two → Prop) (x y : A) (e : x = x) (d : x = y)
  (h : P (Eq.rec (motive := fun _ _ => Two) .a e) (Eq.rec (motive := fun _ _ => Two) .a d)) :
  P .a (Eq.rec (motive := fun _ _ => Two) .a d) := h

/- A function on a quotient at a class. -/
def not_by_quotient : Prop := ∀ {A : Type} (P : Two → Prop) (r : A → A → Prop) (f g : A → Two)
  (c : ∀ x y, r x y → f x = f y) (x : A) (h : P (Quot.lift f c (Quot.mk r x))), P (g x)
theorem by_quotient {A : Type} (P : Two → Prop) (r : A → A → Prop) (f g : A → Two)
  (c : ∀ x y, r x y → f x = f y) (x : A) (h : P (Quot.lift f c (Quot.mk r x))) : P (f x) := h

/- Two levels that have the same value at all values of their parameters. -/
def not_by_levels.{u, v} : Prop := ∀ (P : Prop → Prop) (h : P Trivial.{max u v}), P Trivial.{u}
theorem by_levels.{u, v} (P : Prop → Prop) (h : P Trivial.{max u v}) : P Trivial.{max v u} := h
end Conversion
