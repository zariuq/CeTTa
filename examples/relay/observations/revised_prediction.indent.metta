# Start checking the learned program. Save an independent reader.
include("prediction.metta")

def candidates($samples):
    filter-atom(&typed-checked, $c, fits-all($c, $samples))

def confirm($proof, $witness, $law):
    let Ready{$submit} = &receiver in [$submit, @For{checks{$proof, $witness, $law}, 250000}]

def prepare($world, $input):
    let $xs = samples($world) in case candidates($xs):
        [] => Inconsistent
        [$term] => let* Claim{$out, $proof, $witness, $law} = prediction-proof($term, $input),
            $action = @Rule{read{Samples{$xs}}, Prediction{$input, $out}},
            $claim = @checks{$proof, $witness, $law} in
            offer($world, $action, Model(describe($term), $out), $claim, proof-reader($claim))
        $many => Underdetermined
bind!(&old-data, cons-atom(Obs(&test, [5]), &seed))
bind!(&lab, world:recorded(cons-atom(Samples(&old-data), [])))
bind!(&old, prepare(&lab, 3))
summary(&old)
bind!(&history, let Proposal{$model, $claim, $job, $g, $ticket} = &old in
    let Page{[], paused} = guest:visit($job, 500) in work:fork($job))
watch-claim(&old)
work:view(&history)

# Withdraw the measurement before publication.
replace-samples(&lab, &seed)
prepare(&lab, 3)
publish(&old)
let Proposal{$model, $claim, $job, $g, $ticket} = &old in
    Blocked(commit($g, $ticket), work:cancel($job), world:facts(&lab))
let Report{[accepted{}], Unproved{$n}, Withheld{0}, Waiting{0}} =
    guest:visit(&history, 2000000) in Historical(Checked, work:cancel(&history))

# A different answer to the same experiment selects a different program.
replace-samples(&lab, cons-atom(Obs(&test, [4]), &seed))
bind!(&new, prepare(&lab, 3))
summary(&new)
let* Proposal{$_model, checks{$old-proof, $_t, $_a}, $_job, $_g, $_ticket} = &old,
    Proposal{$model, checks{$p, $t, $a}, $job, $g, $ticket} = &new in
    OldProof(confirm($old-proof, $t, $a))
watch-claim(&new)
publish(&new)
world:facts(&lab)
let Proposal{$model, $claim, $job, $g, $ticket} = &new in work:cancel($job)
