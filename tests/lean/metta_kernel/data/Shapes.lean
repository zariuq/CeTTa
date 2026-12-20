import Lean
/-! Types with one constructor of every kind, for `lean_kernel_structures.metta`. -/

axiom A : Type
axiom a : A
axiom b : A
axiom B : A → Type
axiom k : (x : A) → B x
axiom P : Prop
axiom p : P
axiom Q : Prop
axiom q : Q
axiom R : A → Prop
axiom r : (x : A) → R x

/-- The type of the second field depends on the first one. -/
structure S where
  one : A
  two : B one

/-- One parameter. -/
structure Box (α : Type) where
  content : α

/-- A proposition whose fields are proofs. -/
structure Both (P Q : Prop) : Prop where
  left : P
  right : Q

/-- A proposition with data on which the next field depends. -/
inductive Exist : Prop
  | mk (w : A) (h : R w) : Exist

/-- A proposition with data on which nothing depends. -/
inductive Loose : Prop
  | mk (w : A) (h : P) : Loose

/-- A proposition with data on which only the last field depends. -/
inductive Later : Prop
  | mk (w : A) (h : P) (e : R w) : Later

/-- A proposition where the second field depends on a proof. -/
inductive Chain : Prop
  | mk (h : P) (e : h = h) (f : Q) : Chain

/-- One index. -/
inductive At : A → Type
  | mk (x : A) (y : A) : At x

/-- One index, which does not depend on the fields. -/
inductive Ix : A → Type
  | mk (y : A) : Ix a

/-- A recursive type with one constructor. -/
inductive Loop : Type
  | mk (next : Loop) : Loop

/-- Two constructors. -/
inductive Two : Type
  | left (x : A) | right (x : A)

-- It may be a proposition for some levels: `Maybe.{u} (α : Sort u) : Sort u` with `mk (x : α)`.
open Lean in
run_meta do
  let u := Level.param `u
  let product (x : Name) (a b : Expr) := Expr.forallE x a b .default
  let mk : Constructor := ⟨`Maybe.mk, product `α (.sort u)
    (product `x (.bvar 0) (.app (.const `Maybe [u]) (.bvar 1)))⟩
  let type : InductiveType := ⟨`Maybe, product `α (.sort u) (.sort u), [mk]⟩
  addDecl (.inductDecl [`u] 1 [type] false)

axiom s : S
axiom box : Box A
axiom both : Both P Q
axiom exist : Exist
axiom loose : Loose
axiom later : Later
axiom chain : Chain
axiom at_a : At a
axiom ix : Ix a
axiom loop : Loop
axiom two : Two
axiom maybe.{u} : (α : Sort u) → Maybe α

/-- The type of the field has a universe parameter. -/
structure Carrier.{u} where
  type : Type u

axiom carrier.{u} : Carrier.{u}
