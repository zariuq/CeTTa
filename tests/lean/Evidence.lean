module

prelude
public import Init.Notation
public import Init.Data.Nat.Log2

/-! Conversion under binders, repeated hypotheses and dependent types. -/

public section
set_option autoImplicit false

namespace Evidence

theorem identity (P : Prop) (h : P) : P := h

theorem twice (P : Prop) (f : P → P → P) (h : P) : P := f h h

theorem use (P : Prop) (h : P) : P := identity P (identity P h)

theorem betaRight (P : Prop) (h : P) : (fun Q : Prop => Q) P := h

theorem betaLeft : ∀ P : Prop, (fun Q : Prop => Q) P → P := fun _ h => h

theorem betaHead : ∀ P : Prop, P → (fun Q : Prop => Q) (P → P) → P := fun _ h f => f h

theorem lifted (P : Prop) (f : (fun Q : Prop => Q) P → P) (h : P) :
    (fun Q : Prop => Q) P := f h

theorem etaLeft (A : Type) (F : (A → A) → Prop) (f : A → A)
    (h : F (fun a => f a)) : F f := h

theorem etaRight (A : Type) (F : (A → A) → Prop) (f : A → A)
    (h : F f) : F (fun a => f a) := h

theorem irrelevant (P : Prop) (F : P → Prop) (p q : P) (h : F p) : F q := h

universe u v

theorem dependent {A : Sort u} (p : A → Prop) (x : A) (h : p x) : p x := h

theorem imaxParam (A : Type) (B : Sort u) (P : Sort u → Prop) (h : P (A → B)) : P (A → B) := h

theorem imaxPositive (A : Sort u) (P : Sort (max 1 u) → Prop)
    (h : P (A → A → Prop)) : P (A → A → Prop) := h

namespace Installed

def pass (A : Sort u) (x : A) := x

theorem delta (A : Sort u) (p : A → Prop) (x : A) (h : p x) : p (pass A x) := h

theorem annotated (P : Prop) (h : P) : P :=
  let x : P := h
  let y : P := x
  y

inductive Bit where
  | low
  | high

theorem iota (P Q : Prop) (h : Q) : Bit.rec (motive := fun _ => Prop) P Q Bit.high := h

theorem k (h : Eq Bit.low Bit.low) (x : Bit) :
    Eq (Eq.rec (motive := fun _ _ => Bit) x h) x := Eq.refl x

inductive Sole (A : Sort u) where
  | point

theorem unitEta (A : Sort u) (x y : Sole A) : Eq x y := Eq.refl x

theorem numeral : Eq (nat_lit 3) (Nat.succ (Nat.succ (Nat.succ Nat.zero))) := Eq.refl _

opaque choice : Bit := Bit.low

theorem choiceType : Eq choice choice := Eq.refl choice

theorem liftAt {A : Sort u} {r : A → A → Prop} {B : Sort v}
    (f : A → B) (h : ∀ a b, r a b → Eq (f a) (f b)) (a : A) :
    Eq ((fun q : Quot r => Quot.lift f h q) (Quot.mk r a)) (f a) := Eq.refl _

theorem indAt {A : Sort u} (r : A → A → Prop) {p : Quot r → Prop}
    (h : ∀ a, p (Quot.mk r a)) (a : A) :
    Eq (Quot.ind h (Quot.mk r a)) (h a) := Eq.refl _

end Installed

namespace Projected

structure Pair (A : Type u) (B : A → Type u) where
  left : A
  right : B left

theorem samePair {A : Type u} {B : A → Type u} (p : Pair A B) : Eq p p := Eq.refl p

theorem dependentField {A : Type u} {B : A → Type u} (p : Pair A B) :
    Eq (α := B p.left) p.right p.right := Eq.refl p.right

theorem reduceField {A : Type u} {B : A → Type u} (x : A) (y : B x) :
    Eq (Pair.right (Pair.mk x y : Pair A B)) y := Eq.refl y

theorem applyField (A : Type u) (x : A) :
    Eq ((Pair.left (Pair.mk (fun y : A => y) x : Pair (A → A) (fun _ => A))) x) x :=
  Eq.refl x

theorem expandPair {A : Type u} {B : A → Type u} (p : Pair A B) :
    Eq p (Pair.mk p.left p.right) := Eq.refl p

structure Witness (P : Prop) (Q : P → Prop) : Prop where
  proof : P
  dependent : Q proof

theorem dependentProof {P : Prop} {Q : P → Prop} (x : Witness P Q) :
    Q x.proof := x.dependent

theorem numeralField (x : Nat) :
    Eq (Pair.right (Pair.mk x (nat_lit 3) : Pair Nat (fun _ => Nat)))
       (Nat.succ (Nat.succ (Nat.succ Nat.zero))) :=
  Eq.refl _

end Projected

namespace Numerals

theorem sum : Eq (Nat.add (nat_lit 123456789) (nat_lit 987654321)) (nat_lit 1111111110) :=
  Eq.refl _

theorem truncated : Eq (Nat.sub (nat_lit 1000000) (nat_lit 1000001)) (nat_lit 0) :=
  Eq.refl _

theorem ordered : Eq (Nat.ble (nat_lit 1000000) (nat_lit 1000001)) true :=
  Eq.refl _

theorem equal : Eq (Nat.beq (nat_lit 123456789) (nat_lit 123456789)) true :=
  Eq.refl _

theorem product : Eq (Nat.mul (nat_lit 654321) (nat_lit 1000)) (nat_lit 654321000) :=
  Eq.refl _

theorem power : Eq (Nat.pow (nat_lit 2) (nat_lit 80)) (nat_lit 1208925819614629174706176) :=
  Eq.refl _

end Numerals

namespace Division

-- Some operands have to be computed first. No large number is ever unrolled.
theorem values :
    And (Eq (Nat.div (Nat.succ (nat_lit 99999999999999999999)) (nat_lit 7)) (nat_lit 14285714285714285714))
      (And (Eq (Nat.div (nat_lit 10) (nat_lit 0)) (nat_lit 0))
        (And (Eq (Nat.log2 (nat_lit 8)) (nat_lit 3))
          (Eq (Nat.div (Nat.add (nat_lit 4) (nat_lit 6)) (Nat.sub (nat_lit 5) (nat_lit 2))) (nat_lit 3)))) :=
  And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _) (Eq.refl _)))

end Division

namespace Nested

-- The rules of Rose.rec_1 are for the constructors of List at Rose.
inductive Rose where
  | node : Nat → List Rose → Rose

noncomputable def count (t : Rose) : Nat :=
  Rose.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun _ _ n => Nat.succ n) Nat.zero (fun _ _ m n => Nat.add m n) t

theorem inner (a b : Nat) :
    Eq (count (Rose.node a (List.cons (Rose.node b List.nil) List.nil))) (Nat.succ (Nat.succ Nat.zero)) :=
  Eq.refl _

end Nested

end Evidence
