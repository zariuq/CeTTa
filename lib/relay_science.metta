; Finite experiment design with exact uniform transition tickets. Every
; occurrence of (Edge model state action observation next) is one ticket.
; Only compare likelihood counts after verifying the same positive number
; of tickets at every reachable step. Priors are equal. Candidate experiments
; are action words, ordered first by length and then by canonical syntax.
!(import! &self relay (answers length))

(= (traces $model $state $word)
   (case $word
     ((() ())
      ($actions
       (let* ((($a $rest) (decons-atom $actions))
              ((Reply $o $next)
               (edges $model $state $a))
              ($later (traces $model $next $rest)))
         (cons-atom $o $later))))))

(= (predictions $m $word) (answers (quote (traces $m start $word))))
(= (likelihood $model $word $observed)
   (count (reify (let $path (traces $model start $word)
      (if (== $path $observed) seen (fail))))))
(= (ticket-revision $m $n $word $data)
   (let* (($a (likelihood $m $word $data)) ($b (likelihood $n $word $data)))
     (if (== (+ $a $b) 0) (Anomaly $data) (Posterior $m $a (+ $a $b)))))

(= (edges $model $state $action)
   (match &self (Edge $model $state $action $o $to) (Reply $o $to)))
(= (calibrated $width $m $state $word)
   (if (== $word ()) True
       (let* ((($a $rest) (decons-atom $word))
              ($rows (answers (quote (edges $m $state $a)))))
         (if (== (length $rows) $width)
           (foldl-atom $rows True $ok (Reply $bit $next)
             (and $ok (calibrated $width $m $next $rest)))
           False))))

(= (comparable $k $m $n $word)
   (and (> $k 0) (and (calibrated $k $m start $word)
                      (calibrated $k $n start $word))))
(= (explain $k $m $n $word)
   (if (comparable $k $m $n $word)
       (let* (($left (predictions $m $word)) ($right (predictions $n $word)))
         (if (== $left $right) (Same $word $left) (Separates $word $left $right)))
       (Unknown $word)))

(= (words $alphabet $n)
   (if (== $n 0) ()
       (cons-atom (superpose $alphabet) (words $alphabet (- $n 1)))))

(= (experiments $k $m $n $alphabet $depth)
   (let* (($word (words $alphabet $depth))
          ((Separates $w $a $b) (explain $k $m $n $word)))
      $w))
(= (find-test $k $m $n $alphabet $depth $limit)
   (if (> $depth $limit) (Unknown $limit)
       (let $tests (answers (quote (experiments $k $m $n $alphabet $depth)))
          (if (== () $tests)
              (find-test $k $m $n $alphabet (+ $depth 1) $limit)
              (Experiment (car-atom $tests))))))
(= (synthesize $k $m $n $alphabet $limit) (find-test $k $m $n $alphabet 1 $limit))

; Instruments are linear records. Prediction reads the models; only a
; committed instrument action produces a sample in the evidence ledger.
(= (revise $width $m $n $word $data)
   (if (comparable $width $m $n $word)
       (ticket-revision $m $n $word $data)
       (Unknown $word)))

(= (observe $instrument $actions)
   (case $actions
     ((() ())
      ($items
        (let* ((($action $rest) (decons-atom $items))
               ($permit (world:grant $instrument (quote
                  (Rule (, (take (State $i)) (take (Next $i $action $o $j)))
                        (, (Sample $i $action $o) (State $j))))))
               ($offer (propose $permit)))
          (case (if (== $offer no-match) no-match (commit $permit $offer))
            (((Committed ((Sample $site $a $answer) (State $next)))
               (let $tail (observe $instrument $rest)
                 (case $tail (((Unknown $missing) $tail)
                              ($values (cons-atom $answer $values))))))
             ($cause (Unknown $cause)))))))))

(= (investigate $instrument $width $m $n $alphabet $limit)
   (case (synthesize $width $m $n $alphabet $limit)
     (((Experiment $word)
       (case (observe $instrument $word)
         (((Unknown $cause) (Unknown $cause))
          ($data (Evidence $word $data (revise $width $m $n $word $data))))))
      ($open $open))))
