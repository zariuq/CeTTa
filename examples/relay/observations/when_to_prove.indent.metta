# Before each answer, give proof search at most the requested fuel.
# A paused search still allows the ordinary answer.
include("square_law.metta")
import-as!(&self, mathematics, math)
bind!(&desk, world:recorded(@[Active{}]))
bind!(&pass, world:grant(&desk, @Rule{read{Active{}}, `,`{}}))
bind!(&ticket, propose(&pass))
bind!(&ordinary, live:prepare(&measure, &goal, none, &pass, &ticket))

def advance($job, $fuel):
    case take($job, 1, $fuel):
        Page{[], paused} => Searching($job)
        $page => let* $_ = work:cancel($job),
            $reader = live:prepare(&measure, &goal, $page, &pass, &ticket) in
            Serving($reader)

def consider($state, $size, $fuel):
    case $state:
        Waiting{$prices} => case math:break-even($size + 1, $prices):
            Defer{$_direct, $_best, $next} => Waiting($next)
            Inspect{$_direct, $_best, $_scan} => advance(square:search(), $fuel)
            $_ => Serving(&ordinary)
        Searching{$job} => advance($job, $fuel)
        $_ => $state

def reader($state):
    case $state:
        Serving{$chosen} => $chosen
        $_ => &ordinary

def requests($state, $calls):
    case $calls:
        [] => case $state:
            Searching{$job} => let $_ = work:cancel($job) in []
            $_ => []
        $more => let* [Request{$size, $fuel}, $rest] = decons-atom($more),
            $next = consider($state, $size, $fuel),
            $result = live:ask(reader($next), Query(Results, $size)) in
            cons-atom(Reply(car-atom($next), $result), requests($next, $rest))

# Potential savings of 6, 14 and 22 cross the setup price of 40.
bind!(&calls, @[Request{1, 1}, Request{2, 1}, Request{3, 1}, Request{1, 20000000}, Request{2, 1}])
requests(Waiting(Prices(40, 1, 10, 1, 1)), &calls)
lean:live()
