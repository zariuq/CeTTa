; Three observers see only pairs of binary events. Each reports
; the same two frequencies and the frequency of their intersection.
!(import-as! &self probability dm)
(= (symmetric $together)
   (Charts (AB 1/2 1/2 $together) (AC 1/2 1/2 $together) (BC 1/2 1/2 $together)))
!(dm:join (symmetric 1/10))
!(dm:join (symmetric 1/4))
!(dm:law (symmetric 1/4) 0)
!(dm:law (symmetric 1/4) 1/8)

; P(C | A) can coincide with the screening prediction even when
; testing both branches reveals the assumption to be false.
!(dm:infer (symmetric 1/4) 0)
!(dm:infer (symmetric 1/4) 1/8)
!(dm:infer (symmetric 2/5) 2/5)

; A damaged report is not evidence that the underlying events conflict.
!(dm:join (Charts (AB 0 0 0) (AC 1 0 0) (BC 0 0 0)))
!(dm:join (Charts (AB 1 1 0) (AC 1 1 1) (BC 1 1 1)))
!(dm:infer (symmetric 1/4) 1/2)
!(dm:infer (Charts (AB 0 0 0) (AC 0 0 0) (BC 0 0 0)) 0)
