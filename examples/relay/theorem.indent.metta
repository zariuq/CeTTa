import!(&self, develop, [by-refl])

twice :: Nat -> Nat
def twice($n):
    $n + $n

theorem twice_add(n: Nat):
    twice(n) == n + n

twice(21)
car-atom(type:check(Ref(twice_add, 3), Id(Nat, twice(3), 6)))
