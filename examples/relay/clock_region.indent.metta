import!(&self, region)
import!(&self, develop, [develop])
develop(&self, @[
    data(Clock, tick, tock),
    next(`:`, Clock, `->`, Clock),
    `=`(next(tick), tock),
    `=`(next(tock), tick),
    theorem(back, c(`:`, Clock), next(next(c)) == c, induction(c))])

# A declaration alone cannot justify a computation.
alleged :: Pi(c, Clock, Id(Clock, Ref(next, Ref(next, c)), c))

bind!(&clock, region:freeze())
bind!(&plain, region:open(&clock, Plain, Clock, []))
bind!(&time, region:open(&clock, Time, Clock, @[back]))

def reading($scope):
    let Derived(Normal($term), $proof) = region:derive(&clock, $scope,
        @type:normal(fn(c, Clock, Ref(next, Ref(next, c))))) in $term
reading(&plain)
reading(&time)

# Plain's result can be compared in Time. Its spelling would be wrong.
region:reuse(&clock, &plain, &time, Conversion)
region:reuse(&clock, &plain, &time, Normal)
region:reuse(&clock, &time, &plain, Conversion)

def try-back($scope):
    region:derive(&clock, $scope, @type:check(
        fn(c, Clock, Refl(c)),
        Pi(c, Clock, Id(Clock, Ref(next, Ref(next, c)), c))))
try-back(&plain)
let Derived(Checked($claim), $proof) = try-back(&time) in
    Evidence($proof, car-atom(type:check($proof, $claim)))
car-atom(type:check(fn(c, Clock, Refl(c)),
    Pi(c, Clock, Id(Clock, Ref(next, Ref(next, c)), c))))

region:open(&clock, Time, Clock, @[next])
region:open(&clock, Time, Clock, @[alleged])

# A witness that the hand points at tick, carried across two steps.
def carry-tick($scope):
    region:derive(&clock, $scope, @type:transport(
        fn(x, Clock, Id(Clock, x, tick)),
        fn(c, Clock, c), fn(c, Clock, Ref(next, Ref(next, c)))))
carry-tick(&plain)
let Derived(Checked($goal), $move) = carry-tick(&time) in
    Carried(car-atom(type:check($move, $goal)),
            type:normal(App(App($move, tick), Refl(tick))),
            car-atom(type:infer(App(App($move, tock), Refl(tock)))))

# Vertex 2 marks tick so that the cycle has two distinguishable states.
import!(&self, set)
def picture(tick):
    Picture(0, [[1, 2], [0], []])
def picture(tock):
    Picture(1, [[1, 2], [0], []])
def meaning($c):
    set:interpret(picture($c), aczel)

let Derived(Checked($claim), $proof) = try-back(&time) in
    map-atom([tick, tock], $from,
        let $to = next($from) in
            Edge($from, $to,
                set:member(meaning($to), meaning($from)),
                set:member(meaning($from), meaning($from)),
                next($to) == $from,
                car-atom(type:check(App($proof, $from),
                    Id(Clock, Ref(next, Ref(next, $from)), $from)))))
set:interpret(picture(tick), foundation)

# Read each constructor in the checked module, then compile its integer tag.
def position($f, $state):
    case module:query(&clock, @type:normal(App($f, $state))):
        Answers([Normal(Clock, tick)]) => Tag(0)
        Answers([Normal(Clock, tock)]) => Tag(1)
        $other => Outside(clock)

def transition($f):
    let* Tag($a) = position($f, tick), Tag($b) = position($f, tock) in
        fn(x, if x == 0: $a else: { if x == 1: $b else: { -1 } })

bind!(&turn, let Derived(Normal($f), $proof) = region:derive(&clock, &time,
    @type:normal(fn(c, Clock, Ref(next, Ref(next, Ref(next, c)))))) in
    method:prepare(transition($f)))

method:check(transition(@Lam(Clock, Ref(next, idx(0)))), method:plan(&turn))
method:check(transition(reading(&time)), method:plan(&turn))
App(&turn, 0)
App(&turn, 1)
App(&turn, 2)
method:stats(&turn)

# Project the verified transition table to a module for temporal questions.
def clock-module($move):
    let $one = transition(@fn(c, Clock, Ref(next, c))) in
        case method:plan($move):
            not-method => @clock-module($move)
            $plan => case method:check($one, $plan):
                matches => let* $labels = ["tick", "tock"],
                                $a = index-atom($labels, App($move, 0)),
                                $b = index-atom($labels, App($move, 1)) in
                               format-args("Module Pulse {\n  Theory Pulse() {\n    Types { Clock; }\n    Terms { \"tick\" . |- : Clock; \"tock\" . |- : Clock; }\n    Rewrites {\n      FromTick : \"tick\" ~> \"{}\";\n      FromTock : \"tock\" ~> \"{}\";\n    }\n  }\n  theory Pulse()\n}", [$a, $b])
                different => Invalid(transition)
                $other => @clock-module($move)
