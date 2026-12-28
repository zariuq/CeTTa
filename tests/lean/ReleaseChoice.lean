import Init

namespace Relay

theorem inhabitedProp : ∀ {P : Prop}, Nonempty P → P := @Classical.choice.{0}

theorem twice (P : Prop) (h : Nonempty (Nonempty P)) : P :=
  (fun w : ∀ A : Prop, Nonempty A → A => w P (w (Nonempty P) h)) (@Classical.choice.{0})

end Relay

#print axioms Relay.inhabitedProp
#print axioms Relay.twice
