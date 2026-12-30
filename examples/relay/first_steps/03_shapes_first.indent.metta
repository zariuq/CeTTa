Shape :: Inductive{0, Sort{0}, Constructors{
    rect{Pi{w, Nat, Pi{h, Nat, Shape}}},
    square{Pi{s, Nat, Shape}}}}

area :: Shape -> Nat
def area(rect{$w, $h}):
    $w * $h
def area(square{$s}):
    $s * $s

area(rect(3, 4))
area(square(5))

bad-area :: Shape -> Nat
def bad-area(rect{$w, $h}):
    $w * $h
def bad-area(square{$s}):
    True

bad-area(rect(3, 4))
type:infer(bad-area(square(5)))
