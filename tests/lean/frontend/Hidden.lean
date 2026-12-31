module

public import Init.Data.Nat.Power2.Lemmas
public import Std.Data.String.ToNat

set_option Elab.async false

/- The proof of `Nat.nextPowerOfTwo_eq_iff` uses a constant that no other module sees. Lean has made it in the module of
that theorem, and its name says that it is private in another one. -/
public theorem le_of_nextPowerOfTwo {n m : Nat} (h : n.nextPowerOfTwo = m) : n ≤ m :=
  (Nat.nextPowerOfTwo_eq_iff.mp h).1

/- The proofs in `Std.Data.String.ToNat` use modules that it imports without telling others. -/
public theorem toNat_repr (n : Nat) : (Nat.repr n).toNat? = some n := Nat.toNat?_repr n
