# Moving a prefix to the end preserves the sum, even with repeated entries.
Numbers :: Inductive{0, Sort{0}, Constructors{
    Nil{Numbers}, Cons{Pi{x, Nat, Pi{tail, Numbers, Numbers}}}}}

join-lists :: Numbers -> Numbers -> Numbers
def join-lists(Nil, $ys):
    $ys
def join-lists(Cons{$x, $xs}, $ys):
    Cons($x, join-lists($xs, $ys))

total :: Numbers -> Nat
def total(Nil):
    0
def total(Cons{$x, $xs}):
    $x + total($xs)

include("retained_score.metta")
bind!(&book, develop(&self, @[
    known(Nat),
    theorem(add-base, [n, `:`, Nat], zero + n == n),
    theorem(add-left, [m, n, `:`, Nat], succ(m) + n == succ(m + n)),
    theorem(add-zero, [m, `:`, Nat], m + zero == m, induction(m), using(add-base, add-left)),
    theorem(add-succ, [m, n, `:`, Nat], m + succ(n) == succ(m + n),
        induction(m), using(add-base, add-left)),
    theorem(add-comm, [m, n, `:`, Nat], m + n == n + m,
        induction(m), using(add-base, add-left, add-zero, add-succ)),
    theorem(add-assoc, [k, m, n, `:`, Nat], (k + m) + n == k + (m + n),
        induction(k), using(add-base, add-left)),
    known(Numbers), existing(join-lists), existing(total)], Context))

bind!(&append-goal, @theorem(total-join, [l, r, `:`, Numbers],
    total(join-lists(l, r)) == total(l) + total(r), using(add-assoc)))
def rotation-law($lemma):
    let $claim = &append-goal in
        @theorem(total-rotate, [l, r, `:`, Numbers],
            total(join-lists(r, l)) == total(join-lists(l, r)),
            using(by($claim, $lemma), add-comm))

bind!(&append-job, auto(&self, &book, &append-goal))
bind!(&first, take(&append-job, 1, 1))
bind!(&lemma, let Page{[Proved{Definition{$_, $p}}], complete} = take(&append-job, 4, 4000000) in $p)
bind!(&goal, rotation-law(&lemma))
bind!(&job, auto(&self, &book, &goal))
bind!(&second, take(&job, 1, 1))
bind!(&answer, take(&job, 4, 7000000))
bind!(&law, plan:law(&self, &goal, &answer))
def review():
    let Has{$p, $t} = &law in Proof(car-atom(type:check($p, $t)), $t)

bind!(&desk, world:recorded(@[Active{}]))
bind!(&pass, world:grant(&desk, @Rule{read{Active{}}, `,`{}}))
bind!(&ticket, propose(&pass))
bind!(&plain, live:prepare(&measure, &goal, none, &pass, &ticket))
bind!(&ready, live:prepare(&measure, &goal, &answer, &pass, &ticket))

let $p = &first in $p
let $p = &second in $p
review()
live:ask(&plain, Query(Results, 3))
live:ask(&ready, Query(Work, 3))
live:ask(&ready, Query(Results, 3))
add-atom(&self, unrelated)
live:ask(&ready, @Query{Results, Items{[1, 1, 1]}})
live:ask(&ready, @Query{Results, Items{[2, 2, 2]}})

# Retain the old proof, but change the computation on nonempty lists.
remove-atom(&self, `=`(total(Cons{$x, $xs}), $x + total($xs)))
add-atom(&self, `=`(total(Cons{$x, $xs}), $x))
review()
live:ask(&ready, Query(Results, 3))
world:revoke(&desk, &pass)
live:ask(&ready, Query(Results, 3))
