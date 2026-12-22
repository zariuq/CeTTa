{-# OPTIONS --safe --cubical --without-K #-}
module ReadingPaths where

open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical using (i0; i1; primINeg)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡ᵖ_)

-- A proof of inductive identity gives a line. No converse conversion
-- or principle identifying programs by their execution is postulated.
fromId : ∀ {ℓ} (A : Set ℓ) (x y : A) → x ≡ y → x ≡ᵖ y
fromId A x .x refl i = x

pointwise : ∀ {a b} (A : Set a) (B : A → Set b)
              (f g : (x : A) → B x) → ((x : A) → f x ≡ g x) → f ≡ᵖ g
pointwise A B f g h i x = fromId (B x) (f x) (g x) (h x) i

backwards : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ᵖ y → y ≡ᵖ x
backwards p i = p (primINeg i)

atArgument : ∀ {a b} {A : Set a} {B : A → Set b} {f g : (x : A) → B x} →
               f ≡ᵖ g → (x : A) → f x ≡ᵖ g x
atArgument p x i = p i x

-- Endpoints compute, including when the codomain depends on x.
first : ∀ {ℓ} {A : Set ℓ} {x y : A} (p : x ≡ᵖ y) → p i0 ≡ x
first p = refl

last : ∀ {ℓ} {A : Set ℓ} {x y : A} (p : x ≡ᵖ y) → p i1 ≡ y
last p = refl

-- A constant family is the simply typed case.
simple : ∀ {a b} {A : Set a} {B : Set b} (f g : A → B) →
           ((x : A) → f x ≡ g x) → f ≡ᵖ g
simple {A = A} {B = B} = pointwise A (λ _ → B)

indN : ∀ {ℓ} (P : Nat → Set ℓ) → P zero →
         ((k : Nat) → P k → P (suc k)) → (n : Nat) → P n
indN P z step zero = z
indN P z step (suc n) = step n (indN P z step n)

J : ∀ {a b} (A : Set a) (x : A) (M : (y : A) → x ≡ y → Set b) →
      M x refl → (y : A) → (p : x ≡ y) → M y p
J A x M d .x refl = d

reflexivity : ∀ {a} {A : Set a} (x : A) → x ≡ x
reflexivity x = refl

annotate : ∀ {a} (A : Set a) → A → A
annotate A x = x
