module

prelude
public import Init.Notation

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

theorem etaLeft (P : Prop) (F : (P → P) → Prop) (f : P → P)
    (h : F (fun a => f a)) : F f := h

theorem etaRight (P : Prop) (F : (P → P) → Prop) (f : P → P)
    (h : F f) : F (fun a => f a) := h

theorem irrelevant (P : Prop) (F : P → Prop) (p q : P) (h : F p) : F q := h

universe u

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

end Evidence
