/-! What a constant rests on, for `lean_axioms.metta`. The test says of each constant what
`#print axioms` says of it, but for `Alone`. -/
namespace Rests

theorem nothing (a : Prop) (h : a) : a := h
theorem directly (a b : Prop) (h : a ↔ b) : a = b := propext h
theorem through_a_theorem (a b : Prop) (h : a ↔ b) : b = a := (directly a b h).symm
theorem in_two_ways {A : Type} (p q : A → Prop) (h : ∀ x, p x ↔ q x) : p = q :=
  funext fun x => propext (h x)

/-- The type of its constructor cites `directly`. -/
inductive Marked : (a b : Prop) → a = b → Prop
  | mk (a b : Prop) (h : a ↔ b) : Marked a b (directly a b h)

theorem through_a_type (a b : Prop) (e : a = b) (m : Marked a b e) : Marked a b e := m
theorem through_a_constructor (a b : Prop) (h : a ↔ b) : ∃ e : a = b, Marked a b e := ⟨_, .mk a b h⟩
theorem through_a_recursor (a b : Prop) (e : a = b) (m : Marked a b e) : a ↔ b :=
  Marked.rec (motive := fun _ _ => a ↔ b) (fun h => h) m

/-- Its type cites another axiom. -/
axiom assumed (a b : Prop) (e : a = b) : Marked a b e
theorem from_both (a : Prop) : Marked a a rfl := assumed a a rfl

/- Two types of one declaration. The second one cites `directly`, and the first one does not. -/
mutual
inductive Alone : Prop
  | mk : Alone
inductive Other : Prop
  | mk (a b : Prop) (h : a ↔ b) (m : Marked a b (directly a b h)) : Other
end
end Rests
