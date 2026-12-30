import!(&self, develop, [develop])

atom price{apple, 3}
atom price{bread, 5}
atom price{milk, 4}

def item-price($name):
    match(&self, price{$name, $p}, $p)

def total(nil):
    0
def total(cons($x, $xs)):
    item-price($x) + total($xs)

def append-list(nil, $ys):
    $ys
def append-list(cons($x, $xs), $ys):
    cons($x, append-list($xs, $ys))

bind!(&cart1, @cons(apple, cons(bread, nil)))
bind!(&cart2, @cons(milk, nil))

# Initial total
total(&cart1)
total(append-list(&cart1, &cart2))

# Law: total of two lists is sum of totals
develop(&self, @[
    theorem(total-append,
            xs(`:`, List), ys(`:`, List),
            total(append-list(xs, ys)) == total(xs) + total(ys),
            induction(xs))])

# Change apple's price from 3 to 10
let* $old = match(&self, price{apple, $p}, $p),
     $r = remove-atom(&self, @price{apple, $old}),
     $a = add-atom(&self, @price{apple, 10}) in
    Changed(apple, $old, 10)

# New total vs law
total(&cart1)
total(append-list(&cart1, &cart2)) == total(&cart1) + total(&cart2)
