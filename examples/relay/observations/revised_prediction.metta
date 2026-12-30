; The same typed learner and the probe it selected in learned_map.
; A checked prediction can be true of an old program even after
; the data supporting that program change.
!(include "prediction.metta")

; The observations used to choose a candidate are exactly the ones
; the proposal reads. Changing the batch invalidates that proposal.
(= (candidates $samples)
   (filter-atom &typed-checked $c (fits-all $c $samples)))

(= (confirm $proof $witness $law)
   (let (Ready $submit) &receiver
     ($submit (quote (For (checks $proof $witness $law) 250000)))))

(= (prepare $world $input)
   (let $xs (samples $world)
     (case (candidates $xs)
       ((() Inconsistent)
        (($term)
          (let* (((Claim $out $proof $witness $law) (prediction-proof $term $input))
                 ($action (quote (Rule (read (Samples $xs)) (Prediction $input $out))))
                 ($claim (quote (checks $proof $witness $law))))
            (offer $world $action (Model (describe $term) $out) $claim (proof-reader $claim))))
        ($many Underdetermined)))))
!(bind! &old-data (cons-atom (Obs &test (5)) &seed))
!(bind! &lab (world:recorded (cons-atom (Samples &old-data) ())))
!(bind! &old (prepare &lab 3))
!(summary &old)
!(bind! &history
   (let (Proposal $model $claim $job $g $ticket) &old
     (let (Page () paused) (guest:visit $job 500)
       (work:fork $job))))
!(watch-claim &old)
!(work:view &history)

; The measurement is withdrawn while the proof is being checked.
!(replace-samples &lab &seed)
!(prepare &lab 3)
!(publish &old)
!(let (Proposal $model $claim $job $g $ticket) &old
   (Blocked (commit $g $ticket) (work:cancel $job) (world:facts &lab)))
!(let (Report ((accepted)) (Unproved $n) (Withheld 0) (Waiting 0))
       (guest:visit &history 2000000)
   (Historical Checked (work:cancel &history)))

; A new answer to the same probe selects a different program.
!(replace-samples &lab (cons-atom (Obs &test (4)) &seed))
!(bind! &new (prepare &lab 3))
!(summary &new)
!(let* (((Proposal $_model (checks $old-proof $_t $_a) $_job $_g $_ticket) &old)
        ((Proposal $model (checks $p $t $a) $job $g $ticket) &new))
    (OldProof (confirm $old-proof $t $a)))
!(watch-claim &new)
!(publish &new)
!(world:facts &lab)
!(let (Proposal $model $claim $job $g $ticket) &new (work:cancel $job))
