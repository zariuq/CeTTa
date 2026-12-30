# The program runs on its own. Search reads these same definitions.
plus :: Nat -> Nat -> Nat
def plus(zero, $n):
    $n
def plus(succ{$m}, $n):
    succ(plus($m, $n))

Numbers :: Inductive{0, Sort{0}, Constructors{
    Nil{Numbers}, Cons{Pi{x, Nat, Pi{tail, Numbers, Numbers}}}}}

join-lists :: Numbers -> Numbers -> Numbers
def join-lists(Nil, $ys):
    $ys
def join-lists(Cons{$x, $xs}, $ys):
    Cons($x, join-lists($xs, $ys))

len :: Numbers -> Nat
def len(Nil):
    0
def len(Cons{$x, $xs}):
    1 + len($xs)

rotate :: Numbers -> Numbers -> Numbers
def rotate($l, $r):
    join-lists($r, $l)

def cuts(Nil):
    Cut(Nil, Nil)
def cuts(Cons{$x, $xs}):
    Cut(Nil, Cons($x, $xs))
def cuts(Cons{$x, $xs}):
    let Cut{$l, $r} = cuts($xs) in Cut(Cons($x, $l), $r)
def measure-cuts($xs):
    let Cut{$l, $r} = cuts($xs) in At(len($l), len(rotate($l, $r)))

import!(&self, develop, [develop, auto])
bind!(&book, develop(&self, @[
    known(Nat), existing(plus),
    theorem(plus-zero, [m, `:`, Nat], plus(m, zero) == m, induction(m)),
    theorem(plus-succ, [m, n, `:`, Nat], plus(m, succ(n)) == succ(plus(m, n)), induction(m)),
    theorem(plus-comm, [m, n, `:`, Nat], plus(m, n) == plus(n, m),
        induction(m), using(plus-zero, plus-succ)),
    known(Numbers), existing(join-lists), existing(len), existing(rotate)], Context))

# Let the search choose which list to induct on.
bind!(&length-law, @theorem(len-join, [l, r, `:`, Numbers],
    len(join-lists(l, r)) == plus(len(l), len(r))))
bind!(&length, auto(&self, &book, &length-law))
take(&length, 1, 1)
bind!(&lemma, let Page{[Proved{Definition{$T, $p}}], complete} = take(&length, 4, 2000000) in $p)
let $p = &lemma in
    car-atom(type:check($p, Pi(l, Numbers, Pi(r, Numbers,
        Id(Nat, len(join-lists(l, r)), plus(len(l), len(r)))))))

# Reuse the length proof in a proof about rotation.
bind!(&claim, let* $p = &lemma, $law = &length-law in
    @theorem(len-rotate, [l, r, `:`, Numbers],
        len(rotate(l, r)) == len(join-lists(l, r)), using(by($law, $p), plus-comm)))
bind!(&job, auto(&self, &book, &claim))
take(&job, 1, 1)
bind!(&result, take(&job, 4, 3000000))

def review(Page{[Proved{Definition{$T, $p}}], complete}):
    Evidence(car-atom(type:check($p, $T)),
        car-atom(type:check($p, Pi(l, Numbers, Pi(r, Numbers,
            Id(Nat, len(rotate(l, r)), len(join-lists(l, r))))))))
review(&result)
car-atom(type:infer(Ref(len-rotate)))

measure-cuts(Cons(zero, Cons(zero, Cons(zero, Nil))))

# Keep the caller fixed. Only the saved statement survives.
remove-atom(&self, `=`(rotate($l, $r), join-lists($r, $l)))
add-atom(&self, `=`(rotate($l, $r), join-lists($l, $l)))
review(&result)
take(auto(&self, &book, &claim), 4, 3000000)
measure-cuts(Cons(zero, Cons(zero, Cons(zero, Nil))))
