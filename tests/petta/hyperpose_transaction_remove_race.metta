; Repeated concurrent transactions alongside direct additions and removals on
; &self complete without host failures and leave every addition and removal intact.
(= (seed-round $r)
   (progn
     (add-atom &self (seed 4 $r))
     (add-atom &self (seed 5 $r))
     (add-atom &self (seed 6 $r))
     (add-atom &self (seed 7 $r))
     (add-atom &self (keep 0 $r))))

(= (one-round $r)
   (progn
     (seed-round $r)
     (let $res
       (sort-atom (collapse (hyperpose (
         (transaction (let $_ (add-atom &self (kept 0 $r)) (done 0)))
         (transaction (let $_ (add-atom &self (kept 1 $r)) (done 1)))
         (transaction (let $_ (add-atom &self (kept 2 $r)) (done 2)))
         (transaction (let $_ (add-atom &self (kept 3 $r)) (done 3)))
         (let $_ (remove-atom &self (seed 4 $r)) (done 4))
         (let $_ (remove-atom &self (seed 5 $r)) (done 5))
         (let $_ (remove-atom &self (seed 6 $r)) (done 6))
         (let $_ (remove-atom &self (seed 7 $r)) (done 7))
         (transaction (let $_ (add-atom &self (kept 8 $r)) (done 8)))
         (let $_ (add-atom &self (more 9 $r)) (done 9))
         (transaction (let $_ (add-atom &self (kept 10 $r)) (done 10)))
         (let $_ (add-atom &self (more 11 $r)) (done 11))))))
       (== (length $res) 12))))

(= (run-rounds $n)
   (if (<= $n 0)
       true
       (if (one-round $n) (run-rounds (- $n 1)) false)))

!(run-rounds 60)
!(length (collapse (match &self (kept $k $r) ($k $r))))
!(length (collapse (match &self (more $k $r) ($k $r))))
!(length (collapse (match &self (seed $k $r) ($k $r))))
!(length (collapse (match &self (keep 0 $r) $r)))
