; k people each choose an amount from 1 through the spending limit.
; The public result is the total, so several plans can look identical.
(= (bid $cap) $cap)
(= (bid $cap) (if (> $cap 1) (bid (- $cap 1)) (empty)))

(= (allocate $k $cap $used)
   (if (== $k 0) $used
     (chain (bid $cap) $amount
       (if (<= (+ $used $amount) $cap)
         (allocate (- $k 1) $cap (+ $used $amount))
         (empty)))))

; Instead let everyone choose, then test the final balance.
(= (settle $k $cap $used)
   (if (== $k 0) (if (<= $used $cap) $used (empty))
     (let $amount (bid $cap)
       (settle (- $k 1) $cap (+ $used $amount)))))

!(allocate 2 4 0)
!(settle 2 4 0)
