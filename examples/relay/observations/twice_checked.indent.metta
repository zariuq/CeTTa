# Discover the universal law and stop once during discovery.
import!(&self, develop, [auto])
import!(&self, article)
import!(&self, checker)
import!(&self, system)

twice :: Nat -> Nat
def twice($n):
    $n + $n

bind!(&goal, @Pi{n, Nat, Id{Nat, twice{n}, n + n}})
bind!(&search, let $t = &goal in auto($t, []))
take(&search, 1, 1)
bind!(&found, take(&search, 3, 20000))
work:cancel(&search)

# Keep the original statement for comparison. Send only its evidence.
bind!(&sent, let Page{[Proved{Definition{$t, $p}}], complete} = &found in
    article:certify(ExplicitPaths, @checks{$p, $t}, 600000))
bind!(&receiver, checker:open(ExplicitPathsProofs))
bind!(&mode, if system:args() == @[probes]:
    Probes
else: { Outcomes })

def review($question):
    let* Ready{$ask} = &receiver, $mode = &mode in [$ask, @Review{$question, $mode}]

def pause(Reviewing{$phase, $step}):
    Paused($phase, [$step, Visit(1)])

def finish(Reviewing{$phase, $step}):
    [$step, Visit(20000000)]

def current():
    let* Certified{$name, checks{$e, $p, $t}} = &sent, $live = &goal in
        Live(twice(0), twice(21), car-atom(type:check($p, $live)))

bind!(&read, let Certified{$name, checks{$e, $p, $t}} = &sent in
    review(@Infer{checks{$e}, 1000000}))
pause(&read)
bind!(&replay, finish(&read))
pause(&replay)
current()

# Both versions give zero at zero. Only the original doubles 21.
remove-atom(&self, @`=`{twice{$n}, $n + $n})
add-atom(&self, @`=`{twice{$n}, $n})
current()

let* Inferred{$name, checks{$proof, $term, $claim}} = finish(&replay),
    Certified{$name, checks{$old, $p, $t}} = &sent,
    $source = &goal,
    Elaborated{$sort, $new} = type:elaborate($source),
    $changed = review(@For{checks{$proof, $term, $new}, 1000000}) in
    Result(Original($proof == $old, $term == $p, $claim == $t,
                    car-atom(type:check($term, $claim))),
           Revised($claim == $new, finish($changed)))
