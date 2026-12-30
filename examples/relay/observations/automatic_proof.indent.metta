import!(&self, develop, [auto])

twice :: Nat -> Nat
def twice($n):
    $n + $n

# Resume the same search and check its answer independently.
let* $job = auto(@Pi{n, Nat, Id{Nat, twice{n}, n + n}}, []),
     $first = take($job, 1, 1),
     Page{[Proved{Definition{$T, $proof}}], complete} = take($job, 3, 20000) in
    result($first, car-atom(type:check($proof, $T)))

# No candidate proved the first goal. The second has a supplied proof.
take(auto(@Id{Nat, zero, succ{zero}}, []), 3, 20000)
take(auto(@Nat, [True, zero]), 3, 20000)
