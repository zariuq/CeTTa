; rounds 1000 in petta on 1 worker
; Somebody reads the space whenever something is taken out: whoever finds the token puts
; the next one there before the reading is over.  The places of what has gone are used again.
!(bind! &line (new-space))
!(let $_ (add-atom &line (token 0)) (add-atom &line (mark 0)))
(= (pass-on)
   (match &line ($what $k)
     (if (== $what mark) ()
         (let* (($_ (remove-atom &line (token $k))) ($_ (remove-atom &line (mark $k)))
                ($m (+ $k 1)) ($_ (add-atom &line (token $m))))
           (add-atom &line (mark $m))))))
(= (turns $n) (if (== $n 0) () (let* (($_ (collapse (pass-on))) ($m (- $n 1))) (turns $m))))
(= (rounds $n) (if (== $n 0) done (let* (($_ (turns 25)) ($m (- $n 1))) (rounds $m))))
!(println! (rounds ROUNDS))
!(println! (length (collapse (get-atoms &line))))
