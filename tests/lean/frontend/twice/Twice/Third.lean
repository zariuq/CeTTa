module

public import Twice.Function

/-- For this proof Lean makes the equations of `double` as theorems, here in this module. -/
public theorem third (n : Nat) : double (n + 1) = 2 + double n := by rw [double, Nat.add_comm]
