; On several threads an answer that is enough ends the other branches, also one that would
; never end, whatever that has bound and done before.
(= (loop $n) (loop (+ $n 1)))
(= (until-seen) (if (== (collapse (match &self (seen) x)) ()) (until-seen) done))

!(println! (once (hyperpose ((loop 0) plain))))
!(println! (once (hyperpose ((let $x 1 (loop $x)) bound))))
!(println! (once (hyperpose ((progn (add-atom &self (seen)) (let $x 1 (loop $x))) (until-seen)))))
!(println! (seen (collapse (match &self (seen) before))))
!(let $v (once (hyperpose ((let $x 1 (loop $x)) (let $x 2 answer)))) (println! ($v binds $x)))
; In the body of a function as well.
(= (first-of $k) (once (hyperpose ((loop 0) $k))))
!(println! (in-a-body (first-of 7)))
!(println! (bound-there (let $v (first-of $x) (progn (= $x 8) $v))))
; The winning branch may have a race of its own.
!(println! (once (hyperpose ((hyperpose ((loop 0) nested)) (empty)))))
