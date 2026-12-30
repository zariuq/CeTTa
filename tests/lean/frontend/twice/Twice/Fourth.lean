module

public import Twice.Function

/-- Here as well, and none of the two modules sees the other one. -/
public theorem fourth (n : Nat) : 2 + double n = double (n + 1) := by rw [double, Nat.add_comm]
