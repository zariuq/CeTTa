def twice($n):
    $n + $n

def factorial($n):
    if $n <= 1:
        1
    else:
        $n * factorial($n - 1)

def sum-list(nil):
    0
def sum-list(cons($x, $xs)):
    $x + sum-list($xs)

twice(21)
factorial(5)
sum-list(cons(10, cons(20, cons(12, nil))))
