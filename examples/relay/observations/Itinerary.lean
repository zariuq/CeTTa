import Init

/-! A route records the intermediate stop and the two subroutes.
The receiver fixes the reversal and asks about equality of whole routes. -/
noncomputable section

namespace Itinerary

inductive Path : Nat → Nat → Type where
  | hop (a b : Nat) : Path a b
  | join (a k b : Nat) (left : Path a k) (right : Path k b) : Path a b

def reverse (a b : Nat) (p : Path a b) : Path b a :=
  Path.rec (motive := fun i j _ => Path j i) (fun i j => Path.hop j i)
    (fun i k j _ _ l r => Path.join j k i r l) p

def roundTrip : Prop :=
  ∀ (a b : Nat) (p : Path a b), reverse b a (reverse a b p) = p

end Itinerary
