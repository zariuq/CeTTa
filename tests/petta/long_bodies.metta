; An equation may be as long, and nested as deep, as its author likes. Here
; programs write the bodies: a chain of conditions, a sum, and nested lets.
(= (conditions $n $x $rest)
   (if (== $n 0) $rest
       (conditions (- $n 1) $x (cons if (cons (cons == (cons $x (cons $n ())))
                                              (cons (cons hit (cons $n ())) (cons $rest ())))))))
!(let $body (conditions 6000 $x none) (add-atom &self (= (place $x) $body)))
!(place 1)
!(place 6000)
!(place 6001)
!(collapse (let $x (superpose (3 4000 0)) (place $x)))

(= (sum $n $x) (if (== $n 0) $x (cons + (cons 1 (cons (sum (- $n 1) $x) ())))))
!(let $body (sum 6000 $x) (add-atom &self (= (more $x) $body)))
!(more 5)
!(more (more 0))

; Each let takes a name of its own, and the last one is the answer.
(= (lets $n $x) (if (== $n 0) $x (let $body (lets (- $n 1) $y) (cons let (cons $y (cons (cons + (cons $x (cons 1 ()))) (cons $body ())))))))
!(let $body (lets 3000 $x) (add-atom &self (= (steps $x) $body)))
!(steps 7)

; A choice at the end of a long chain: the call for 0 has both answers.
(= (choices $x) (cons superpose (cons (cons a (cons b ())) ())))
!(let* (($end (choices $x)) ($body (conditions 3000 $x $end))) (add-atom &self (= (either $x) $body)))
!(collapse (either 5))
!(collapse (either 0))
