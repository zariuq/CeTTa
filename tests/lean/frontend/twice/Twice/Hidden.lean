module

import Twice.First
import Twice.Second

/-- Each of the two theorems rests on a constant `helper` that this file does not see, and these are not the same. -/
theorem both : (∃ n : Nat, n = 1) ∧ ∃ n : Nat, n = 2 := ⟨first, second⟩
