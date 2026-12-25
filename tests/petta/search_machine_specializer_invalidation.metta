(= (inc $x) (+ $x 1))

(= (apply-bag $f) ($f 10))
(= (apply-bag $f) ($f 20))

!(sort-atom (collapse (apply-bag inc)))

; Removing a source equation must invalidate its derived specialized equation.
!(remove-atom &self (= (apply-bag $f) ($f 10)))
!(apply-bag inc)

; Re-adding the source must rebuild the specialization.
!(add-atom &self (= (apply-bag $f) ($f 10)))
!(sort-atom (collapse (apply-bag inc)))

; A call already on its way under a specialization's name is the source's call
; once the specialization is withdrawn: a loop that changes its own relation
; goes on with the equations the relation has now.
(= (grow $f $n)
   (if (== $n 0) done
       (let* (($x ($f $n))
              ($_ (if (== $n 2) (add-atom &self (= (grow $g 0) more)) nothing)))
         (grow $f (- $n 1)))))
!(collapse (grow inc 4))

; With its last equation gone, the call is data under the name it was written with.
(= (vanish $f $n)
   (if (== $n 0) done
       (let* (($x ($f $n))
              ($_ (if (== $n 2) (remove-atom &self (= (vanish $f $n) $body)) nothing)))
         (vanish $f (- $n 1)))))
!(collapse (vanish inc 4))

; The same for a closure, whose specialization takes the values it carries apart.
(= (carry $f $n)
   (if (== $n 0) ($f 0)
       (let $_ (if (== $n 2) (add-atom &self (= (carry $g 0) (more ($g 1)))) nothing)
         (carry $f (- $n 1)))))
(= (plus $k $x) (+ $x $k))
!(collapse (carry (plus 10) 4))
!(collapse (carry (plus 20) 4))

; A transaction's own change counts for the calls it makes, before it commits.
(= (inside $f $n)
   (if (== $n 0) done
       (let $x ($f $n)
         (transaction (let $_ (add-atom &self (= (inside $g 0) more))
                        (collapse (inside $f (- $n 1))))))))
!(inside inc 1)
!(collapse (inside inc 0))

; So does a branch's, for the branch and for the call that waits for it.
(= (branch $f $n)
   (if (== $n 0) done
       (let $x ($f $n)
         (collapse (hyperpose (b (let $_ (add-atom &self (= (branch $g 0) more))
                                   (collapse (branch $f (- $n 1))))))))))
!(branch inc 1)
!(collapse (branch inc 0))

; One value at two positions selects two specializations.
(= (both $f $g $x) (($f $x) ($g $x)))
!(both inc 3 4)
!(both 3 inc 4)
!(both inc inc 4)
