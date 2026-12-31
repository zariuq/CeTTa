module

@[expose] public def double (n : Nat) : Nat := match n with
  | 0 => 0
  | n + 1 => double n + 2
