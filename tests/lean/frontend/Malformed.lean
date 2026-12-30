/-- A family that stands left of an arrow in its own constructor cannot be formed, and no kernel gets it. -/
inductive Negative where
  | mk : (Negative → Nat) → Negative

theorem unharmed : 2 + 2 = 4 := rfl
