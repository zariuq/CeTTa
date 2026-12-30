module

import Twice.Fourth
import Twice.Fifth

/-- Two modules that this file sees have the equations of `double`. The first one is not the one that `fifth` means. -/
theorem demand : 2 + double 1 = double 2 ∧ double 3 = double 2 + 2 := ⟨fourth 1, fifth 1⟩
