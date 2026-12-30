def my-map($f, nil):
    nil
def my-map($f, cons($x, $xs)):
    cons($f($x), my-map($f, $xs))

def my-filter($p, nil):
    nil
def my-filter($p, cons($x, $xs)):
    if $p($x):
        cons($x, my-filter($p, $xs))
    else:
        my-filter($p, $xs)

def compose($f, $g):
    fn(x, $f($g(x)))

def inc($n):
    $n + 1
def dbl($n):
    $n * 2
def big($n):
    $n > 2

my-map(inc, cons(1, cons(2, cons(3, nil))))
my-filter(big, cons(1, cons(2, cons(3, cons(4, nil)))))
App(compose(dbl, inc), 5)
