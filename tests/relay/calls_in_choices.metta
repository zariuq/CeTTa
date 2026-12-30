; A function with one answer can stand in a collection or in a choice. The
; answers come in the same order as if each step were taken by itself.

(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))
(= (up $n $a) (if (== $n 0) $a (let $a (+ $a 1) (up (- $n 1) $a))))
(= (forever $n) (forever (+ $n 1)))

; Each alternative is finished before the next one starts. So the slow one
; comes first if it stands first.
!(superpose ((fib 15) 1))
!(superpose (1 (fib 15)))
!(amb (up 300 0) 5)
!(amb 5 (up 300 0))
; Two that are equal answer twice.
!(superpose ((fib 10) 2 (fib 10)))
!(let $all (reify (superpose ((fib 10) 2 (fib 10)))) (reflect $all))
!(count (reify (superpose ((fib 10) (fib 10)))))
!(superpose ((count (reify (amb (fib 9) (fib 8)))) (fib 7)))
!(let $x (superpose ((fib 5) (fib 6))) (+ $x (superpose ((up 10 0) (up 20 0)))))

; A search goes in turns. So the quick one comes first wherever it stands, and
; an endless one is in nobody's way.
!(let $s (search (amb (up 300 0) (up 20 0))) (take $s 1))
!(let $s (search (amb (up 20 0) (up 300 0))) (take $s 1))
!(let $s (search (amb (up 300 0) (up 20 0) (up 20 0))) (take $s 3))
!(let $s (search (amb (forever 0) 5)) (take $s 1))
!(let $s (search (amb (forever 0) (count (reify (fib 5))))) (take $s 1))

; A neighbour changes the function. The one before it still has the old one.
(= (helper $x) (* $x 2))
!(superpose ((+ (helper 4) 0) (add-atom &self (= (helper $x) (+ $x 1))) (+ (helper 4) 0)))
!(superpose ((+ (helper 9) 0) (remove-atom &self (= (helper $x) (* $x 2))) (+ (helper 9) 0)))

; Numbers that leave a machine word.
(= (power $n) (if (== $n 0) 1 (* 7 (power (- $n 1)))))
!(superpose ((power 5) (power 30) (power 2)))
