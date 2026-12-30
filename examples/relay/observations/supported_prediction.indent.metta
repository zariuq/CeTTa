# A saved calculation may outlive permission to use its result.
include("prediction.metta")
import!(&self, learn)

def agrees($model, Obs{$in, $out}):
    let $prediction = run-candidate($model, $in) in
        if learn:exact($prediction):
            $prediction == $out
        else:
            Unknown

def choice($mode, $ids):
    let Ready{$ask} = &study in [$ask, [$mode, $ids]]

def show-choice($ids):
    case choice(Why, $ids):
        Selected{$term, $basis} => Chosen(describe($term), $basis)
        Ambiguous{$left} => Ambiguous(size-atom($left))
        $other => $other

def begin-check($world, $input):
    let* Selected{$term} = choice(At, samples($world)),
        Claim{$out, $p, $t, $a} = prediction-proof($term, $input),
        $claim = @checks{$p, $t, $a},
        $reader = proof-reader($claim),
        Page{[], paused} = guest:visit($reader, 500) in
        Saved($term, $input, $out, $claim, $reader)

# Each authorization uses its own reader and the current set of sources.
def authorize($world, Saved{$term, $input, $out, $claim, $reader}):
    let $now = samples($world) in case choice(Why, $now):
        Selected{$current, $basis} => if $current == $term:
            let* $rule = @Rule{(take{Slot{$input}}, read{Samples{$now}}), Prediction{$input, $out}},
                $job = work:fork($reader),
                $action = offer($world, $rule, Model(describe($term), $out), $claim, $job) in
                case watch-claim($action):
                    watching => Authorized($basis, $action)
                    $stop => let $_ = work:cancel($job) in $stop
        else:
            Changed(describe($current))
        Ambiguous{$left} => Ambiguous(size-atom($left))
        $other => $other

def report($candidate):
    case $candidate:
        Authorized{$basis, Proposal{$model, $claim, $job, $g, $ticket}} =>
            At($basis, work:view($job), preview($ticket))
        $other => NoGrant($other)

def deliver($selection, $term, $claim, Authorized{$why, Proposal{$m, $evidence, $job, $g, $ticket}}):
    case $selection:
        Selected{$current} => if $current == $term and $claim == $evidence:
            publish(Proposal($m, $evidence, $job, $g, $ticket))
        else:
            Changed
        Ambiguous{$left} => Withheld(Ambiguous(size-atom($left)))
        $other => Withheld($other)

def finish($world, Saved{$term, $input, $out, $claim, $reader}, $candidate):
    case $candidate:
        Authorized{$support, Proposal{$m, $evidence, $job, $g, $ticket}} =>
            let $result = deliver(choice(At, samples($world)), $term, $claim, $candidate) in
                Result($result, work:cancel($job))
        $other => $other

# Start with one measurement. Extend the study after choosing a probe.
bind!(&original, let [$one] = &seed in
    learn:study(&typed-checked, @[Trial{Given{seed}, $one}], agrees))
bind!(&study, let* Ready{$ask} = &original, $x = &test in
    [$ask, @More{[Trial{Either{Given{east}, Given{west}}, Obs{$x, [5]}},
                  Trial{Given{south}, Obs{$x, [4]}}]}])
bind!(&desk, world:recorded(@[Samples{[seed, east, west]}, Slot{3}]))
bind!(&saved, begin-check(&desk, 3))
bind!(&early, authorize(&desk, &saved))
report(&early)

# Withdraw east and revoke the first reader. West can still justify the choice.
replace-samples(&desk, [seed, west])
let Authorized{$basis, Proposal{$m, $claim, $job, $g, $ticket}} = &early in
    Old(world:revoke(&desk, $g), guest:visit($job, 1), commit($g, $ticket), work:cancel($job))
show-choice(samples(&desk))
bind!(&later, authorize(&desk, &saved))
report(&later)
finish(&desk, &saved, &later)
world:facts(&desk)
let Saved{$term, $x, $y, $claim, $job} = &saved in work:cancel($job)
let Ready{$ask} = &study in [$ask, Close]
let Ready{$ask} = &original in [$ask, Close]
