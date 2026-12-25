; Hyperpose branches that define functions in the space they share while every
; branch calls its own new functions and the ones defined before the fork.
(= (inc $x) (+ $x 1))
(= (define $k $i $n $sum)
   (if (== $i $n) $sum
       (let* (($_ (add-atom &self (= (made $k $i) $i)))
              ($v (inc (made $k $i))))
         (define $k (+ $i 1) $n (+ $sum $v)))))
(= (redefine $k $i $n $sum)
   (if (== $i $n) $sum
       (let* (($_ (add-atom &self (= (tag $k) $i)))
              ($v (tag $k))
              ($__ (remove-atom &self (= (tag $k) $i))))
         (redefine $k (+ $i 1) $n (+ $sum (inc $v))))))
!(collapse (hyperpose ((define a 0 60 0) (define b 0 60 0) (define c 0 60 0) (define d 0 60 0))))
!(collapse (hyperpose ((redefine a 0 60 0) (redefine b 0 60 0) (redefine c 0 60 0) (redefine d 0 60 0))))
!(+ (made a 59) (made d 1))
