!(include "../queens_theorem.metta")

; Keep the proofs fixed. Lose one diagonal in the running helper.
; The changed program admits a collision. Check the original and the
; current source readings separately.
!(remove-atom &self (quote (= (safe $q $d (cell $r $rest))
   (if (or (or (== $q $r) (== $q (+ $r $d))) (== $q (- $r $d)))
       False (safe $q (+ $d 1) $rest)))))
!(add-atom &self (quote (= (safe $q $d (cell $r $rest))
   (if (or (or (== $q $r) (== $q (+ $r $d))) (== $q (+ $r $d)))
       False (safe $q (+ $d 1) $rest)))))
!(TwoQueensNow (place 2 2 nil))
!(Earlier (check-queens &original))
!(Changed (check-queens (search-source &self)))
