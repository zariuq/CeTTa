import!(&self, develop, [develop])

def twice($n):
    $n + $n

twice(21)

# Prove a property of twice without redefining it.
develop(&self, @[
    theorem(twice-zero, n(`:`, Nat), twice(zero) == zero, refl(zero)),
    theorem(twice-add, n(`:`, Nat), twice(n) == n + n, induction(n))])
