import Init

namespace NestedProof

inductive Cycle : Prop where
  | via : And Cycle True → Cycle
  | done : Cycle

inductive Twist : Prop where
  | via : Or (And Twist True) (And True Twist) → Twist
  | done : Twist

theorem ok : Cycle := .via ⟨.done, .intro⟩
theorem okTwist : Twist := .via (.inl ⟨.done, .intro⟩)

end NestedProof
