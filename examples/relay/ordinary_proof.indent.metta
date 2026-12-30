# Read the program once, then use its theorem before and after an edit.
import!(&self, develop, [by-term])

twice :: Nat -> Nat
def twice($n):
    $n + $n

twice(21)
type:check(Refl(zero), Id(Nat, twice(zero), zero))

by-term(&self, @[twice-add, [[n, Nat]],
    Id(Nat, twice(n), n + n), Refl(n + n)])

type:check(Ref(twice-add, 2), Id(Nat, twice(2), 4))
remove-atom(&self, @`=`(twice($n), $n + $n))
add-atom(&self, @`=`(twice($n), $n + 1))

twice(21)
type:check(Ref(twice-add, 2), Id(Nat, twice(2), 4))
type:check(Ref(twice-add, 2), Id(Nat, 4, 4))
