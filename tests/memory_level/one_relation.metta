; rounds 20000 in petta on 1 worker
; One relation goes round and round without a break.  A map keeps what was seen last, and
; what was seen before is gone while the relation goes on.
!(bind! &last (new-space map replace))
(= (rounds $n)
   (if (== $n 0) done
       (let* (($k (* $n 1009)) ($text (repr (at $n $k)))
              ($_ (add-atom &last (state (round $n $k $text)))) ($m (- $n 1)))
         (rounds $m))))
!(println! (rounds ROUNDS))
!(println! (collapse (get-atoms &last)))
