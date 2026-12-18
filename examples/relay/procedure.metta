; One compiled procedure over a live coefficient. The argument and
; accumulator are fresh on every call; the code can be used again.
(= (reading $x) (+ $x 3))
(= (sum-observations $n $total)
   (if (<= $n 0) $total (sum-observations (- $n 1) (+ (reading $n) $total))))
!(bind! &procedure (method:prepare (fn n (sum-observations n 0))))
!(method:check (method:source &procedure) (method:plan &procedure))
!(App &procedure 20)
!(method:stats &procedure)
!(add-atom &self (= (irrelevant $x) (+ 21 $x)))
!(App &procedure 3)
!(method:stats &procedure)
!(remove-atom &self (= (reading $x) (+ $x 3)))
!(add-atom &self (= (reading $x) (+ $x 7)))
!(method:valid &procedure)
!(App &procedure 4)
!(method:stats &procedure)
!(remove-atom &self (= (reading $x) (+ $x 7)))
!(add-atom &self (= (reading $sample) (+ $sample 3)))
!(method:valid &procedure)
!(&procedure 5)
!(method:stats &procedure)

; A second occurrence changes the answer bag. Replacing it by a
; cached answer, or by the old program, would both be wrong.
!(add-atom &self (= (reading $sample) (+ $sample 3)))
!(method:valid &procedure)
!(&procedure 2)
!(method:stats &procedure)
