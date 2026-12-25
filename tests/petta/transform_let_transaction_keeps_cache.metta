; A transaction that writes no equation must not discard cached answers of
; memoized or tabled functions.
!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))

!(bind! &r (new-space))

!(change-state! b 0)
(= (m $x) (+ $x (get-state b)))
!(memoize m)
!(memo-warm (m 1))
!(memo-after-tx (collapse (transform &r
  (, (let $v1 (transaction 1))
     (let $v2 (let $_ (change-state! b 3) (m 1))))
  (done $v2))) (m 1))

!(change-state! c 0)
(= (t $x) (+ $x (get-state c)))
!(tabled (t $x))
!(tabled-warm (t 1))
!(tabled-after-tx (collapse (transform &r
  (, (let $v1 (transaction 1))
     (let $v2 (let $_ (change-state! c 3) (t 1))))
  (done $v2))) (t 1))
