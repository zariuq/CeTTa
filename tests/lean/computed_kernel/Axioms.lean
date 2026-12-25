/-! What follows from each of the three axioms of Lean's library, and an axiom of the file itself.
`lean_computed_kernel.metta` checks this file, and the file with something else in the place of what one
of the three says. -/
namespace Axioms

theorem equal_propositions (P Q : Prop) (h : P ↔ Q) : P = Q := propext h
noncomputable def chosen {A : Type} (h : Nonempty A) : A := Classical.choice h
theorem equal_classes {A : Type} (R : A → A → Prop) (a b : A) (h : R a b) : Quot.mk R a = Quot.mk R b := Quot.sound h
axiom one_more : ∀ P : Prop, P → P

end Axioms
