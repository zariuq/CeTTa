module

prelude
public import Init.Prelude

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

end Installed

end Evidence
