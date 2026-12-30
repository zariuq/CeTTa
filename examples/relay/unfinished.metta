!(import! &self effects (AskFor Return Choose Fail))
!(import! &self open)
(= (demand)
  (let $R (quote (fn n Nat Nat))
    (quote (AskFor Nat $R Nat zero (fn x
       (AskFor Nat $R Nat (succ x) (fn y (Return Nat $R Nat y))))))))
(= (paused) (open:run ((zero zero)) (demand)))
; The second address depends on the reply from zero. The first run
; knows only the first reply. Supplying the next reply completes it.
!(open:view (paused))
!(open:resume ((zero zero) ((succ zero) (succ zero))) (paused))
; Changing or withdrawing the first reply invalidates this continuation.
!(open:resume ((zero (succ zero)) ((succ zero) (succ zero))) (paused))
!(open:resume () (paused))
!(open:run ((zero zero) (zero (succ zero))) (demand))
!(open:run ((zero True)) (demand))
!(open:run () (quote (Fail Nat (fn n Nat Nat) Nat)))
; Two occurrences of zero, with the second delivered only after a wake.
(= (twins)
   (let $R (quote (fn n Nat Nat))
      (quote (Choose Nat $R Nat
           (Return Nat $R Nat zero)
           (AskFor Nat $R Nat zero (fn x (Return Nat $R Nat x)))))))
!(open:view (open:run () (twins)))
!(let $row (open:run () (twins))
   (case $row (((Pending $code $why) (open:resume ((zero zero)) $row))
               ($done (fail)))))
!(open:run ((zero zero)) (twins))
; The two zeros look alike. Only the second read a reply. Revising
; this row can retract a finished answer as well as a waiting one.
!(open:revise ((zero (succ zero))) (open:run ((zero zero)) (twins)))
!(open:revise ((zero zero) ((succ zero) zero)) (open:run ((zero zero)) (twins)))
!(open:revise ((zero zero)) (open:run () (twins)))
