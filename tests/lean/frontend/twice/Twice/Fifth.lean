module

public import Twice.Third

/-- The equations of `double` stand in the module `Third` already, and this proof uses those. -/
public theorem fifth (n : Nat) : double (n + 1 + 1) = double (n + 1) + 2 := by rw [double]
