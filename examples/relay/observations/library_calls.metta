; Cross-dialect library calls (prototype). The caller keeps its own choose2l.
!(import! &self (library receiver))
(= (choose2l $xs) local)

!(receiver:ask (petta combinatorics) pairs (1 1 4))
!(let $xs (receiver:ask (petta combinatorics) pairs ()) (Pairs $xs))
!(receiver:ask (he division) divmod (-23 5))
; A held expression does not supply two integers.
!(receiver:ask (he division) divmod ((+ 3 4) 4))
!(let $n (+ 3 4) (receiver:ask (he division) divmod ($n 4)))
!(choose2l (1 1 4))

; A proof travels as data. Check it, change the claim, then withdraw its premise.
!(let (Answers ($proof))
      (receiver:ask (he egraph) batch
        ((Assume dye red crimson) (Explain (box red) (box crimson))))
   (receiver:ask (he egraph) batch
     (Push (Assume dye red crimson)
       (Check (box red) (box crimson) $proof)
       (Check (box red) (box blue) $proof)
      Pop (Check (box red) (box crimson) $proof))))
