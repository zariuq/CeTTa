; Run in HE, PeTTa, Relay or TMeTTa with --profile eager for TMeTTa.
; Expect 17711 directly, 17711 after collection, yes, then 17711 10946 17711.

(= (branch-total $n)
   (if (<= $n 1) $n
       (+ (branch-total (- $n 1)) (branch-total (- $n 2)))))

!(branch-total 22)
!(let $rows (collapse (branch-total 22)) (superpose $rows))
!(case (branch-total 22) ((17711 yes) ($_ no)))
!(let $n (superpose (22 21 22)) (branch-total $n))
