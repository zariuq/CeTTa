/-- A tactic of the project. -/
macro "split_and" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;> first | assumption | omega))
