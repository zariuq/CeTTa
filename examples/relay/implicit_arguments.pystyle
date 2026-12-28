# A type supplied by the next argument
Clock :: Inductive(0, Sort(0), Constructors(tick(Clock), tock(Clock)))
id :: Definition(Pi(A, Sort(0), Pi(x, A, A)), fn(A, fn(x, x)))

let $t = type:infer(Ref(id, $A, tick)) in Inferred($A, $t)
type:normal(Ref(id, tick))
type:infer(Ref(id, Clock))
let Elaborated($T, $term) = type:elaborate(Ref(id, tick)) in
    CheckedAgain($T, type:check($term, $T))

keep :: Definition(
    Pi(A, Sort(0), Pi(B, Sort(0), Pi(x, A, Pi(y, B, A)))),
    fn(A, fn(B, fn(x, fn(y, x)))))

let $t = type:infer(Ref(keep, $A, $B, tick, zero)) in Found($A, $B, $t)
type:normal(Ref(keep, Ref(id, tick), Ref(id, zero)))
let $t = type:infer(Ref(keep, $A, $A, tick, zero)) in
    Conflict(get-metatype($A), car-atom($t))
type:infer(Ref(id, Nat, tick))

# A relation and a predicate together determine the carrier of can.
Steps :: Definition(Pi(S, Sort(0), Sort(1)), fn(S, Pi(x, S, Pi(y, S, Sort(0)))))
Kind :: Definition(Pi(S, Sort(0), Sort(1)), fn(S, Pi(x, S, Sort(0))))
can :: Definition(
    Pi(S, Sort(0), Pi(R, Ref(Steps, S), Pi(P, Ref(Kind, S), Ref(Kind, S)))),
    fn(S, fn(R, fn(P, fn(x, Sigma(y, S, Sigma(r, App(App(R, x), y), App(P, y))))))))

Tick-tock :: Inductive(0, Pi(x, Clock, Pi(y, Clock, Sort(0))),
    Constructors(forth(Tick-tock(tick, tock)), home(Tick-tock(tock, tick))))
turns :: Definition(Ref(Steps, Clock), fn(x, fn(y, Tick-tock(x, y))))
is-tock :: Definition(Ref(Kind, Clock), fn(x, Id(Clock, x, tock)))
witness :: Definition(
    Ref(can, Ref(turns), Ref(is-tock), tick),
    Pair(tock, Pair(forth, Refl(tock))))

let $t = type:infer(Ref(can, $S, Ref(turns), Ref(is-tock), tick)) in Carrier($S, $t)
# Save the inferred carrier in the short application and check it again.
let* Typed($T) = type:infer(Ref(can, $S, Ref(turns), Ref(is-tock), tick)),
     $term = @Ref(can, $S, Ref(turns), Ref(is-tock), tick) in
    Replay($term, type:check($term, $T),
        car-atom(type:check(Ref(can, Nat, Ref(turns), Ref(is-tock), tick), $T)))
type:normal(Fst(Ref(witness)))
type:normal(Fst(Snd(Ref(witness))))
car-atom(type:check(Pair(tick, Pair(forth, Refl(tick))),
    Ref(can, Ref(turns), Ref(is-tock), tick)))
