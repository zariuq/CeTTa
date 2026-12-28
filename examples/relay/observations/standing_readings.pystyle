# Add --relay-text source langdef/definitions/Relay.module.
import!(&self, guest)
import-as!(&self, numerals, nat)
atom temperature{north, 8}
atom temperature{south, 5}
atom temperature{east, 8}

def warmer($n):
    1 + $n

# Ask for the same program in the live Space and as a transferable request.
bind!(&query, @(transform &self:
    temperature{$place, $value}
yield warmer{$value}))
bind!(&plan, guest:project(Space(&self, [warmer]), &query, 22))
bind!(&ordinary, guest:open(document:text(&source), "Ordinary"))

def apply-reading(Guest($id, $ops, $ask), $worker, $n):
    let* $arg = nat:term($n),
         $q = @run(EmptyTable, Start, Call($worker, Return($arg))),
         Inferred($key, $goal, $proof) = $ask(@Query(Infer, $q, 300000)),
         Answer($answer, Start) = index-atom($goal, 4) in
        if Checked($id) == $ask(@Query(Replay($proof), $goal, 300000)):
            nat:read($answer)
        else:
            Unchecked

def live-readings():
    transform &self:
        temperature{$place, $value}
    yield warmer($value)

def checked-readings($worker):
    [apply-reading(&ordinary, $worker, $v) for temperature{$p, $v} in &self]

let* Projection($worker, $text) = &plan,
     $live = collapse(live-readings()),
     $read = collapse(checked-readings($worker)) in
    Readings(answers:values($read), $live == $read, $read == collapse(amb(9, 6)))
guest:project(Space(&self, [warmer]), &query, 21)
guest:project(Space(&self, [warmer]), @(transform &self:
    temperature{$place, $value}
yield warmer{$other}), 22)

# An equivalent grant still needs a fresh proposal.
let* Projection($worker, $text) = &plan,
     $x = [$n for temperature{north, $n} in &self],
     $y = apply-reading(&ordinary, $worker, $x),
     $desk = world:new(@[Sample(north, $x)]),
     $rule = @Rule(take(Sample(north, $x)), Published(north, $y)),
     $first = world:grant($desk, $rule),
     $old = propose($first),
     $before = preview($old),
     $revoked = world:revoke($desk, $first),
     $second = world:grant($desk, $rule),
     $stale = commit($first, $old),
     $crossed = commit($second, $old),
     $unchanged = world:facts($desk),
     $ready = propose($second),
     $sent = commit($second, $ready) in
    Delivery($before, $stale, $crossed, $unchanged, $sent, world:facts($desk))
