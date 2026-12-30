; Each outcome owns its unknowns. Two uses in one outcome share a name.
!(import! &self guest)
!(bind! &image "(step one)\n")
!(bind! &open (quote (Goal test "(A) (transform one (take (A)) (make (Left $x $x))) (transform two (take (A)) (make (Right $z $z)))")))
!(bind! &q (guest:frontier &image &open 100))
!(let (Page ($xs) complete) (take &q 1)
    (let (Contextual $n $site) (scope:generalize $xs) (Trace $n (=alpha (index-atom $xs 1) (quote (outcome (Left $a $a))))
                                  (=alpha (index-atom $xs 2) (quote (outcome (Right $b $b)))))))

; A cycle is a finished graph with no conclusive judgment.
!(bind! &circle (quote (Goal test "(A) (transform again (take (A)) (make (A)))")))
!(bind! &loop (guest:frontier &image &circle 100))
!(guest:visit &loop 1)
!(work:view &loop)
!(guest:visit &loop 1)

; After two expansions the first branch already says accepted. The
; other one can still answer. Do not select or drop either prematurely.
!(bind! &fork (quote (Goal test "(A) (transform one (take (A)) (make (accepted))) (transform two (take (A)) (make (Wait))) (transform next (take (Wait)) (make (answer b)))")))
!(bind! &a (guest:frontier &image &fork 100))
!(guest:visit &a 2)
!(work:view &a)
!(guest:visit &a 2)

; An exhausted allowance is a different result from a resumable cut.
!(bind! &short (guest:frontier &image &fork 2))
!(guest:visit &short 5)
!(work:view &short)
!(guest:visit &short 5)
!(guest:frontier &image &fork 0)
!(guest:frontier &image &fork -1)
!(guest:visit &a -1)
!(guest:visit &a 1)

; A new edge out of a terminal can change the answer. Two replacement
; theories even agree on all public counts. Each has its own search.
!(bind! &rules "(step one) (A) (transform x (take (A)) (make (answer 1))) (transform y (take (A)) (make (answer 2)))")
(= (observe-rules $rules)
   (let* (($reader (transform:frontier $rules 100 Outcomes))
          ((Page () paused) (guest:visit $reader 2))
          ($cut (work:view $reader))
          ((Report $answers (Unproved 0) (Withheld 0) (Waiting 0)) (guest:visit $reader 20))
          ($end (work:view $reader))
          ($_released (work:cancel $reader)))
     (Reading $cut $answers $end)))
!(observe-rules &rules)
!(observe-rules (str:concat &rules " (transform z (take (answer 1)) (make (answer 4)))"))
!(observe-rules (str:concat &rules " (transform z (take (answer 1)) (make (answer 5)))"))
