; Deep recursion under once/collapse and let destinations matching a
; diverging producer finish cleanly inside hyperpose branches.
(= (deep $n) (if (> $n 0) (deep (- $n 1)) ok))
(= (observed-count $n) (size-atom (collapse (deep $n))))
(= (body-first $n) (let $z (body-first (+ $n 1)) (Pair 3 $z)))
(= (via-body-first $n) (let (Pair 5 $x) (body-first $n) $x))
(= (nat) Z)
(= (nat) (let $n (nat) (S $n)))
!(hyperpose ((once (observed-count 20000)) (empty)))
!(hyperpose ((observed-count 20000) (empty)))
!(hyperpose ((collapse (via-body-first 0)) (empty)))
!(hyperpose ((Nat (let Z (nat) yes)) (empty)))
