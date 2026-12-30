; Two sources report the same observation. Save a partial mathematical
; check before authorizing a reader for one particular set of sources.
!(include "prediction.metta")
!(import! &self learn)

(= (agrees $model (Obs $in $out))
   (let $prediction (run-candidate $model $in)
     (if (learn:exact $prediction) (== $prediction $out) Unknown)))

(= (choice $mode $ids)
   (let (Ready $ask) &study ($ask ($mode $ids))))

(= (show-choice $ids)
   (case (choice Why $ids)
      (((Selected $term $basis) (Chosen (describe $term) $basis))
       ((Ambiguous $left) (Ambiguous (size-atom $left)))
       ($other $other))))

; Save the original term, input and claim together. Permission to act
; belongs only to a child of this read-only mathematical search.
(= (begin-check $world $input)
   (let* (((Selected $term) (choice At (samples $world)))
          ((Claim $out $p $t $a) (prediction-proof $term $input))
          ($claim (quote (checks $p $t $a)))
          ($reader (proof-reader $claim))
          ((Page () paused) (guest:visit $reader 500)))
     (Saved $term $input $out $claim $reader)))

(= (authorize $world (Saved $term $input $out $claim $reader))
   (let $now (samples $world)
     (case (choice Why $now)
       (((Selected $current $basis)
         (if (== $current $term)
           (let* (($rule (quote (Rule (, (take (Slot $input)) (read (Samples $now)))
                                      (Prediction $input $out))))
                  ($job (work:fork $reader))
                  ($action (offer $world $rule (Model (describe $term) $out) $claim $job)))
             (case (watch-claim $action)
               ((watching (Authorized $basis $action))
                ($stop (let $_ (work:cancel $job) $stop)))))
           (Changed (describe $current))))
        ((Ambiguous $left) (Ambiguous (size-atom $left)))
        ($other $other)))))

(= (report $candidate)
   (case $candidate
     (((Authorized $basis (Proposal $model $claim $job $g $ticket))
        (At $basis (work:view $job) (preview $ticket)))
      ($other (NoGrant $other)))))

(= (deliver $selection $term $claim (Authorized $why (Proposal $m $evidence $job $g $ticket)))
   (case $selection
     (((Selected $current)
       (if (and (== $current $term) (== $claim $evidence))
          (publish (Proposal $m $evidence $job $g $ticket))
          Changed))
      ((Ambiguous $left) (Withheld (Ambiguous (size-atom $left))))
      ($other (Withheld $other)))))

(= (finish $world (Saved $term $input $out $claim $reader) $candidate)
   (case $candidate
     (((Authorized $support (Proposal $m $evidence $job $g $ticket))
        (let $result (deliver (choice At (samples $world)) $term $claim $candidate)
           (Result $result (work:cancel $job))))
      ($other $other))))

; Start from the first measurement. Only the child knows the
; outcomes of the experiment that distinguishes the two survivors.
!(bind! &original
   (let ($one) &seed
      (learn:study &typed-checked (quote ((Trial (Given seed) $one))) agrees)))
!(bind! &study
   (let* (((Ready $ask) &original) ($x &test))
     ($ask (quote (More ((Trial (Either (Given east) (Given west)) (Obs $x (5)))
                         (Trial (Given south) (Obs $x (4)))))))))
!(bind! &desk (world:recorded (quote ((Samples (seed east west)) (Slot 3)))))
!(bind! &saved (begin-check &desk 3))
!(bind! &early (authorize &desk &saved))
!(report &early)
!(replace-samples &desk (seed west))
!(let (Authorized $basis (Proposal $m $claim $job $g $ticket)) &early
   (Old (world:revoke &desk $g) (guest:visit $job 1) (commit $g $ticket) (work:cancel $job)))
!(show-choice (samples &desk))
!(bind! &later (authorize &desk &saved))
!(report &later)
!(finish &desk &saved &later)
!(world:facts &desk)
!(let (Saved $term $x $y $claim $job) &saved (work:cancel $job))
!(let (Ready $ask) &study ($ask Close))
!(let (Ready $ask) &original ($ask Close))
