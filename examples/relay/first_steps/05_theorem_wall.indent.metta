twice :: Nat -> Nat
def twice($n):
    $n + $n
type:check(Refl(zero), Id(Nat, twice(zero), zero))
