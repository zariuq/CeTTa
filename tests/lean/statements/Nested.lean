/-! Types that are nested in other types, for `lean_statements.metta`. The order in which Lean finds
the nested types gives the recursors their numbers. Everything here is accepted. -/
namespace Nested

inductive L (A : Type) : Type
  | nil : L A
  | cons : A → L A → L A
inductive B (A : Type) : Type
  | mk : A → B A
inductive P (A C : Type) : Type
  | mk : A → C → P A C
mutual
inductive Even (A : Type) : Type
  | nil : Even A
  | cons : A → Odd A → Even A
inductive Odd (A : Type) : Type
  | cons : A → Even A → Odd A
end

/-- They are found in the order `P (B T) (L T)`, `L T`, `B T`. -/
inductive T : Type
  | a : P (B T) (L T) → T
  | b : L T → B T → T

/-- From the outside to the inside: `L (L U)`, `L U`. -/
inductive U : Type
  | a : L (L U) → U

/-- Nested in one of two types: both of them come along. -/
inductive M : Type
  | mk : Odd M → M

/-- The indices come from a definition, so the type of this type has to be computed. -/
inductive N : Type
  | z : N
  | s : N → N
def Rel : Type 1 := N → Type
inductive Q : Rel
  | mk : (n : N) → Q n

/-- Nested in `P` at a type that does not depend on the first argument of `W.mk`. -/
inductive W : Type
  | mk : (n : N) → P W (Q N.z) → W
end Nested
