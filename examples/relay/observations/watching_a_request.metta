; An owner runs trusted payloads in the selected theory. Either the
; inbox or the theory can make the request ready. Race only the two
; read-only notices. A single transaction takes and records a message.
!(import! &self relay (once))

(= (either-changed $left $a $right $b)
   (once (amb (work:after-change $left $a)
              (work:after-change $right $b))))

(= (await-reading $inbox $language $target $answers)
   (let* (($a (work:source-epoch $inbox))
          ($b (work:source-epoch $language))
          ($taken (in $language
                    (transform:commit-one $inbox
                      (, (take (ping $term $label)) (let $target (run $term)))
                      (Used $term $label) $answers))))
     (case (answers:values $taken)
       ((() (case (either-changed $inbox $a $language $b)
              ((Work:Changed (await-reading $inbox $language $target $answers))
               ($why (Stopped $why)))))
        (((Used $term $label)) (Received $term $label))
        ($other (Unexpected $other))))))

; The request arrives, but the desk still reads it as 44.
!(bind! &done (new-space queue))
!(bind! &events (new-space))
!(bind! &desk (new-space))
!(add-atom &desk (= (scale $x) (* $x 11)))
!(add-atom &desk (= (stamp) (add-atom &self touched)))
!(bind! &job (work:live (await-reading &events &desk 40 &done)))
!(take &job 1 8000)
!(add-atom &events (quote (ping (scale 4) (stamp))))
!(take &job 1 8000)
!(match &events (ping $x $y) (Unspent $x $y))

; Change only the desk. The same stored request now yields 40.
!(bind! &mark (work:source-epoch &events))
!(remove-atom &desk (quote (= (scale $x) (* $x 11))))
!(add-atom &desk (= (scale $x) (* $x 10)))
!(work:source-status &events &mark)
!(take &job 1 8000)
!(take &job 1 8000)
!(count (reify (get-atoms &events)))
!(count (reify (match &desk touched yes)))
!(get-atoms &done)
