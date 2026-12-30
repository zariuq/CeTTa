; Two stations begin with the same learned map. Changing one program
; can preserve every training result and still change a new prediction.
!(include "prediction.metta")
!(import! &self learn)

(= (instrument (Stations $east $west) (Reading $station $_))
   (case $station ((East (Use $east)) (West (Use $west)))))
(= (matches-map $term (Reading $_ (Obs $in $out)))
   (let $prediction (run-candidate $term $in)
      (if (learn:exact $prediction) (== $prediction $out) Unknown)))

(= (chosen $model)
   (case $model
     (((Selected (Stations $east $west) $support)
        (Maps (describe $east) (describe $west) $support))
      ($other $other))))
(= (request (Ready $ask) $question) ($ask $question))

; Choose the other checked map which agrees at the seed.
(= (replace-east $models (Stations $east $west))
   (let* (($is (range-atom 0 (size-atom $models)))
          (($i) (filter-atom $is $k (== (index-atom $models $k) $east)))
          (($new) (filter-atom $models $term
             (and (not (== $term $east)) (fits-all $term &seed)))))
      (Replace $i (Stations $new $west))))

(= (prepare-east $world $study $input)
   (let* (($ids (samples $world))
          ((Selected $model) (request $study (At $ids)))
          ((Stations $east $_west) $model)
          ((Claim $out $proof $term $T) (prediction-proof $east $input))
          ($claim (quote (checks $proof $term $T)))
          ($reader (proof-reader $claim))
          ((Page () paused) (guest:visit $reader 500))
          ($rule (quote (Rule (, (take (Slot $input)) (read (Samples $ids)) (read (Using $model)))
                              (Prediction $input $out))))
          ($proposal (offer $world $rule (Model (describe $east) $out) $claim $reader))
          (watching (watch-claim $proposal)))
      $proposal))

(= (replace-program $world $old $new)
   (let* (($rule (quote (Rule (take (Using $old)) (Using $new))))
          ($g (world:grant $world $rule)))
      (car-atom (commit $g (propose $g)))))

!(bind! &programs (map-atom &typed-checked $term (Stations $term $term)))
!(bind! &trials (let* ((($seed) &seed) ($q &test))
   (quote ((Trial (Given seed) (Reading East $seed))
           (Trial (Given west) (Reading West (Obs $q (5))))))))

; Recheck the selection in the current study. The world still checks
; the exact candidate and evidence occurrences at commit time.
(= (publish-east $world $study $proposal)
   (case (request $study (At (samples $world)))
     (((Selected $winner)
       (let $installed (filter-atom (world:facts $world) $row (== (car-atom $row) Using))
         (if (== $installed (quote ((Using $winner))))
             (publish $proposal) (Withheld changed-program))))
      ($other (Withheld $other)))))
