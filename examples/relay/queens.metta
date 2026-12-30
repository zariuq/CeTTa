(= (pick $n) $n)
(= (pick $n) (if (> $n 1) (pick (- $n 1)) (empty)))

(= (safe $q $d nil) True)
(= (safe $q $d (cell $r $rest))
   (if (or (or (== $q $r) (== $q (+ $r $d))) (== $q (- $r $d)))
       False
       (safe $q (+ $d 1) $rest)))

(= (place $k $n $qs)
   (if (== $k 0) $qs
       (let $q (pick $n)
         (if (safe $q 1 $qs)
             (place (- $k 1) $n (cell $q $qs))
             (empty)))))

!(place 8 8 nil)
