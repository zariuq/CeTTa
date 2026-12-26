; An expression whose head has no equation is data: a search under a policy
; evaluates what is inside it once, and closes with it as the answer.
(= (coin) 3)
(= (coin) 6)
(= (twice $x) (Pair $x $x))
(= (large $x) (if (> $x 5) (yes $x) (empty)))
(= (part 1) one)
(: all (-> Atom %Undefined%))
(= (all $body)
   (let (Observation $answers $satisfied $closed $residual $work $status)
        (select 0 (search-policy (control FIFO (demand all) (retain True) (workers 1) (budget 2000))) $body)
     ($answers $closed)))
!(all (Pair 5 2))
!(all (twice (coin)))
!(all (unknown (coin)))
!(all ((part 1) (part 2)))
; An equation that applies and has no result leaves no answer: such a call
; is no data.
!(all (large (coin)))
!(all (large 3))
