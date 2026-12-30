Shape :: Inductive{0, Sort{0}, Constructors{
    rect{Pi{w, Nat, Pi{h, Nat, Shape}}},
    square{Pi{s, Nat, Shape}}}}

mul :: Nat -> Nat -> Nat
def mul(zero, $b):
    0
def mul(succ{$a}, $b):
    $b + mul($a, $b)

area :: Shape -> Nat
def area(rect{$w, $h}):
    mul($w, $h)
def area(square{$s}):
    mul($s, $s)

area(rect(3, 4))
area(square(5))
type:infer(area(rect(3, 4)))

bad-area :: Shape -> Nat
def bad-area(rect{$w, $h}):
    mul($w, $h)
def bad-area(square{$s}):
    True

bad-area(rect(3, 4))
type:infer(bad-area(rect(3, 4)))
