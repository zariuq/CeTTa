; Finite waiting lines of each length, versus the same choices plus
; one endless run. The latter is a separate node, not an edge back to
; the collection of choices. The two schemas generate coherent views.
!(import! &self set)
!(import! &self stream)
!(import! &self stream (Stream Unfold))
(= (delays $d) (cons-atom () (map-atom (range-atom 0 $d) $n ($n))))
(= (finite-waits $d)
    (let $last (+ $d 1)
      (Picture $last (set:cat (delays $d) (cons-atom (range-atom 0 $last) ())))))
(= (with-loop $d)
    (let* (($i (+ $d 1)) ($last (+ $i 1)))
      (Picture $last (set:cat (delays $d)
       (cons-atom (cons-atom $i ()) (cons-atom (range-atom 0 $last) ()))))))
!(bind! &trial (set:investigate (Perspectives finite-waits) (Perspectives with-loop)))
!(take &trial 3)
!(take &trial 2)
; Inspect the actual finite search graphs, not just their depth-4 shadows.
!(bind! &omega (set:interpret (Picture 0 ((0))) aczel))
!(set:member &omega (set:interpret (finite-waits 4) aczel))
!(set:member &omega (set:interpret (with-loop 4) aczel))
; A model that silently changes its earlier answer cannot be continued.
(= (inconsistent $n) (if (== $n 1) (Picture 0 (())) (Picture 0 ((0)))))
!(bind! &bad (set:investigate (Perspectives inconsistent) (Perspectives inconsistent)))
!(take &bad 4)

; A transient mismatch, a persistent one and a budget too small to decide.
(: settling (Definition (Stream Bool) (Unfold Bool Bool True (fn b (Pair b False)))))
(: quiet (Definition (Stream Bool) (Unfold Bool Bool False (fn b (Pair b False)))))
(: lit (Definition (Stream Bool) (Unfold Bool Bool True (fn b (Pair b True)))))
!(stream:compare Bool (Ref settling) (Ref quiet) 1)
!(set:eventually (Ref settling) (Ref quiet) 1)
!(set:eventually (Ref settling) (Ref quiet) 2)
!(set:eventually (Ref settling) (Ref lit) 2)
!(set:replay-tail (Ref settling) (Ref quiet) (EventuallyEqual 1 2))
!(set:replay-tail (Ref settling) (Ref lit) (EventuallyEqual 1 2))

; Many possible futures can share a finite reading.
; Testing the empty set settles at depth 1, but a loop is not isolated.
!(set:probe (set:empty) (Perspectives finite-waits) 0)
!(set:probe (set:empty) (Perspectives finite-waits) 1)
!(set:probe (set:interpret (Picture 0 ((0))) compact) (Perspectives finite-waits) 4)
!(set:probe (set:interpret (Picture 0 ((0))) compact) (Perspectives with-loop) 4)
!(set:probe (Picture 0 ((1) (2) ())) (set:pair (set:empty) (set:empty)) 1)
