# Ordered triples, grouped by the side containing the first position.
include("retained_score.metta")

triples :: Nat -> Nat -> Nat
def triples($left, $right):
    plus(times($left, times(plus($left, $right), plus($left, $right))),
         times($right, times(plus($left, $right), plus($left, $right))))

bind!(&book, plan:book(&self, @[existing(triples)]))
bind!(&goal, @theorem(count-triples, [left, right, `:`, Nat],
    triples(left, right) ==
        times(plus(left, right), times(plus(left, right), plus(left, right))),
    using(times-over-plus)))
bind!(&answer, plan:proof(&book, &goal, 12000000))
bind!(&desk, world:recorded(@[Active{}]))
bind!(&pass, world:grant(&desk, @Rule{read{Active{}}, `,`{}}))
bind!(&ticket, propose(&pass))
bind!(&plain, live:prepare(&measure, &goal, none, &pass, &ticket))
bind!(&ready, live:prepare(&measure, &goal, &answer, &pass, &ticket))

triples(1, 1)
live:ask(&plain, Query(Results, 2))
live:ask(&ready, Query(Results, 2))
live:ask(&ready, Query(Work, 2))

# Both ends still give eight. The middle now gives five.
remove-atom(&self, `=`(triples($left, $right),
    plus(times($left, times(plus($left, $right), plus($left, $right))),
         times($right, times(plus($left, $right), plus($left, $right))))))
add-atom(&self, `=`(triples($left, $right),
    plus(times($left, times(plus($left, $right), plus($left, $right))),
         times($right, times($right, $right)))))
triples(1, 1)
live:ask(&ready, Current)
live:ask(&ready, Query(Results, 2))
world:revoke(&desk, &pass)
live:ask(&ready, Query(Results, 2))
