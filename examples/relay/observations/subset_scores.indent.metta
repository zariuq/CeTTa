# Choose subsets of positions. Equal entries still have separate positions.
Numbers :: Inductive{0, Sort{0}, Constructors{
    Nil{Numbers}, Cons{Pi{x, Nat, Pi{tail, Numbers, Numbers}}}}}

len :: Numbers -> Nat
def len(Nil):
    0
def len(Cons{$x, $xs}):
    1 + len($xs)

subsets :: Numbers -> Nat
def subsets(Nil):
    1
def subsets(Cons{$x, $xs}):
    2 * subsets($xs)

power :: Nat -> Nat
def power(zero):
    1
def power(succ{$k}):
    2 * power($k)

include("retained_score.metta")
bind!(&book, develop(&self, @[
    known(Nat), known(Numbers), existing(len),
    existing(power), existing(subsets)], Context))
bind!(&goal, @theorem(count-by-length, [xs, `:`, Numbers],
    subsets(xs) == power(len(xs))))
bind!(&job, auto(&self, &book, &goal))
bind!(&first, take(&job, 1, 1))
bind!(&answer, take(&job, 3, 4000000))
bind!(&law, plan:law(&self, &goal, &answer))
def review():
    let Has{$p, $t} = &law in Proof(car-atom(type:check($p, $t)), $t)

bind!(&desk, world:recorded(@[Active{}]))
bind!(&pass, world:grant(&desk, @Rule{read{Active{}}, `,`{}}))
bind!(&ticket, propose(&pass))
bind!(&plain, live:prepare(&measure, &goal, none, &pass, &ticket))
bind!(&ready, live:prepare(&measure, &goal, &answer, &pass, &ticket))

subsets(Cons(3, Cons(1, Cons(1, Nil))))
let $page = &first in $page
review()
live:ask(&plain, Query(Results, 3))
live:ask(&ready, Query(Work, 3))
live:ask(&ready, Query(Results, 3))
add-atom(&self, unrelated)
live:ask(&ready, @Query{Results, Items{[3, 1, 1]}})

# Now the answer on a nonempty list is its first element.
remove-atom(&self, `=`(subsets(Cons{$x, $xs}), 2 * subsets($xs)))
add-atom(&self, `=`(subsets(Cons{$x, $xs}), $x))
review()
live:ask(&ready, Query(Results, 3))
world:revoke(&desk, &pass)
live:ask(&ready, Query(Results, 3))
