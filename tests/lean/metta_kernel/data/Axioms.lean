/-! The axioms of the library, and the quotient with its rule. -/

theorem same_propositions (p q : Prop) (h : p ↔ q) : p = q := propext h

noncomputable def chosen (α : Type) (h : Nonempty α) : α := Classical.choice h

theorem same_classes (α : Type) (r : α → α → Prop) (a b : α) (h : r a b) : Quot.mk r a = Quot.mk r b := Quot.sound h

theorem lifted (α β : Type) (r : α → α → Prop) (f : α → β) (h : ∀ a b, r a b → f a = f b) (a : α) :
    Quot.lift f h (Quot.mk r a) = f a := rfl

theorem every_class (α : Type) (r : α → α → Prop) (p : Quot r → Prop) (h : ∀ a, p (Quot.mk r a)) (x : Quot r) : p x :=
  Quot.ind h x
