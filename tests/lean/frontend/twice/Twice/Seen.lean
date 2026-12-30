module

import Twice.First
import Twice.Two

/-- This file sees one of the two. The theorem that it uses rests on the other one. -/
theorem mine : helper = 2 ∧ ∃ n : Nat, n = 1 := ⟨helper_eq, first⟩
