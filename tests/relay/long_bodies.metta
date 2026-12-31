; An equation may be as long, and nested as deep, as its author likes. Here
; programs write the bodies: a chain of conditions, and a sum.
(= (conditions $n $x $rest)
   (if (== $n 0) $rest
       (conditions (- $n 1) $x (quote (if (== $x $n) (hit $n) $rest)))))
!(let $body (conditions 6000 $x none) (add-atom &self (= (place $x) $body)))
!(place 1)
!(place 6000)
!(place 6001)

(= (sum $n $x $rest)
   (if (== $n 0) $rest (sum (- $n 1) $x (quote (+ 1 $rest)))))
!(let $body (sum 6000 $x $x) (add-atom &self (= (more $x) $body)))
!(more 5)
!(more (more 0))
