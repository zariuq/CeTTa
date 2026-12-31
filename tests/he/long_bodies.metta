; An equation may be as long, and nested as deep, as its author likes. Here
; programs write the bodies: a chain of conditions, and a sum.
(: conditions (-> Number Atom Atom %Undefined%))
(= (conditions $n $x $rest)
   (if (== $n 0) (add-atom &self (= (place $x) $rest))
       (let $m (- $n 1) (conditions $m $x (if (== $x $n) (hit $n) $rest)))))
!(conditions 300 $x none)
!(place 1)
!(place 300)
!(place 6001)

(: sum (-> Number Atom Atom %Undefined%))
(= (sum $n $x $rest)
   (if (== $n 0) (add-atom &self (= (more $x) $rest))
       (let $m (- $n 1) (sum $m $x (+ 1 $rest)))))
!(sum 300 $x $x)
!(more 5)
!(more (more 0))
