/-! What `lean_statements.metta` reads: each kind of declaration and, among the types, each case that
the record of a declaration tells apart. Everything here is accepted. -/
namespace Records

inductive Two | a | b

/- Two propositions that need each other. They are eliminated into propositions only. -/
mutual
inductive P : Prop
  | p : Q → P
inductive Q : Prop
  | q : P → Q
end

/- The first of these two types has projections. -/
mutual
inductive Label
  | mk (tag : Two) (below : Chain)
inductive Chain
  | nil
  | cons (first : Label)
end

def Label.tag (l : Label) : Two := l.1
theorem tag_mk (t : Two) (c : Chain) : (Label.mk t c).tag = t := rfl

/-- The quotient, which comes with four constants. -/
def class_of.{u} {A : Sort u} (r : A → A → Prop) (a : A) : Quot r := Quot.mk r a

theorem class_eq.{u} {A : Sort u} (r : A → A → Prop) (a b : A) (h : r a b) : class_of r a = class_of r b :=
  Quot.sound h

opaque some_tag : Two := Two.a

/-- Two level parameters, one of them with the name that a recursor would like to have. -/
inductive Pair.{u, u_1} (A : Type u) (B : Type u_1) : Type (max u u_1)
  | mk : A → B → Pair A B

/- The second of these two propositions has an index. Its type may not be the first one. -/
mutual
inductive Fact : Prop
  | holds
inductive Marked : Two → Prop
  | a : Marked Two.a
end
end Records
