twice :: Nat -> Nat
def twice($n):
    $n + $n

factorial :: Nat -> Nat
def factorial(0):
    1
def factorial($n):
    $n * factorial($n - 1)

def sum-list(nil):
    0
def sum-list(cons($x, $xs)):
    $x + sum-list($xs)

twice(21)
factorial(5)
sum-list(cons(10, cons(20, cons(12, nil))))
