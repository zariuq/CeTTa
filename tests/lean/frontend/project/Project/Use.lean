import Project.Tactic

theorem both (a b : Nat) (h : a < b) : a < b ∧ a + 1 ≤ b := by split_and
