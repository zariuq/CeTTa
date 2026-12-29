; The caller can keep its own word choose2l.
!(import! &self (library receiver))
(= (choose2l $xs) local)

!(receiver:ask (petta combinatorics) pairs (1 1 4))
!(let $xs (receiver:ask (petta combinatorics) pairs ()) (Pairs $xs))
!(receiver:ask (he division) divmod (-23 5))
; A held expression does not supply two integers.
!(receiver:ask (he division) divmod ((+ 3 4) 4))
!(let $n (+ 3 4) (receiver:ask (he division) divmod ($n 4)))
!(choose2l (1 1 4))
