; Positive reactive transform + negative bare-name non-collision test for
; lib/transform_waiting.metta.
!(import! &self (library transform_waiting))

; ---- Negative non-collision controls: user bare names remain unpolluted ------

(= (choose $x) (my-choice $x))
(= (choose $x $y) (my-pair-choice $x $y))
(= (else $x $y) (my-else $x $y))
(= (par $x) (my-par $x))
(= (await $x) (my-await $x))
(= (whenever $x) (my-whenever $x))
(= (waiting $x) (my-waiting $x))

!(test (choose 42) (my-choice 42))
!(test (choose left right) (my-pair-choice left right))
!(test (else primary backup) (my-else primary backup))
!(test (par task) (my-par task))
!(test (await signal) (my-await signal))
!(test (whenever event) (my-whenever event))
!(test (waiting inbox) (my-waiting inbox))

; ---- Positive test 1: transform:choose & transform:else ----------------------

!(bind! &q (new-space))
!(bind! &out (new-space))

!(test (transform:else (transform &q (take (absent-item $x)) (got $x)) fallback-val) fallback-val)

!(add-atom &q (right 7))
!(test (transform:choose
         (transform &q (take (left $x)) (from-left $x))
         (transform &q (take (right $y)) (from-right $y)))
       (from-right 7))
!(test (collapse (match &q (right $y) $y)) ())

; None can fire -> empty
!(test (collapse (transform:choose
                   (transform &q (take (left $x)) $x)
                   (transform &q (take (right $y)) $y)))
       ())

; transform:else fires when ready and never runs fallback
!(add-atom &q (ready 11))
!(test (transform:else (transform &q (take (ready $x)) (took $x)) (add-atom &out bad-fallback))
       (took 11))
!(test (collapse (match &out bad-fallback bad-fallback)) ())

; ---- Positive test 2: transform:await + transform:waiting + auto-retire ------

!(test (is-space (transform:waiting &q)) True)
!(test (transform:await (transform &q (take (job $x)) (add-atom &out (got-job $x)))) ())
!(test (size-atom (collapse (get-atoms (transform:waiting &q)))) 1)
!(test (collapse (match &out (got-job $x) $x)) ())

; Adding two jobs and driving wakes the once-rule exactly once and retires it.
!(add-atom &q (job 1))
!(add-atom &q (job 2))
!(let $_ (transform:drive)
   (test (size-atom (collapse (match &out (got-job $x) $x))) 1))
!(test (size-atom (collapse (match &q (job $x) $x))) 1)
!(test (collapse (get-atoms (transform:waiting &q))) ())

; ---- Positive test 3: transform:await with nested transform:choose -----------

!(bind! &reply (new-space))
!(bind! &cancel (new-space))
!(test (transform:await
         (transform:choose
           (transform &reply (take (answer $v)) (add-atom &out (replied $v)))
           (transform &cancel (take stop) (add-atom &out cancelled))))
       ())
!(test (size-atom (collapse (get-atoms (transform:waiting &reply)))) 1)
!(add-atom &cancel stop)
!(let $_ (transform:drive)
   (test (collapse (match &out cancelled cancelled)) (cancelled)))
!(add-atom &reply (answer 99))
!(let $_ (transform:drive)
   (test (collapse (match &out (replied $v) $v)) ()))
!(test (collapse (match &reply (answer $v) $v)) (99))
!(test (collapse (get-atoms (transform:waiting &reply))) ())

; ---- Positive test 4: transform:whenever + cancellation via transform:waiting

!(bind! &stream (new-space))
!(test (transform:whenever (transform &stream (take (ev $x)) (add-atom &out (seen $x)))) ())
!(test (size-atom (collapse (get-atoms (transform:waiting &stream)))) 1)

!(add-atom &stream (ev a))
!(add-atom &stream (ev b))
!(let $_ (transform:drive)
   (test (sort-atom (collapse (match &out (seen $x) $x))) (a b)))
; Whenever stays waiting until explicitly cancelled.
!(test (size-atom (collapse (get-atoms (transform:waiting &stream)))) 1)

; Cancel by removing from (transform:waiting &stream).
!(let $ws (transform:waiting &stream)
   (let $_ (collapse (match $ws $rule (remove-atom $ws $rule)))
     (test (collapse (get-atoms $ws)) ())))
!(add-atom &stream (ev c))
!(let $_ (transform:drive)
   (test (sort-atom (collapse (match &out (seen $x) $x))) (a b)))
!(test (collapse (match &stream (ev $x) $x)) (c))

; ---- Positive test 5: transform:par ------------------------------------------

!(bind! &pbox (new-space))
!(test (transform:par
         (transform:await (transform &pbox (take (ping $x)) (add-atom &out (pong $x))))
         (add-atom &pbox (ping 77)))
       ())
!(test (collapse (match &out (pong $x) $x)) (77))

; ---- Positive test 6: transform:saturate -------------------------------------

!(bind! &graph (new-space))
!(add-atom &graph (edge a b))
!(add-atom &graph (edge b c))
!(test (transform:saturate &graph
         ((base (read (edge $x $y)) (make (reach $x $y)))
          (step (read (reach $x $y) (edge $y $z)) (make (reach $x $z))))
         8)
       complete)
!(test (sort-atom (collapse (match &graph (reach $x $y) ($x $y))))
       ((a b) (a c) (b c)))

; ---- Positive test 7: open-pattern await retirement NEVER deletes independent awaits

!(bind! &iso (new-space))
!(bind! &iso-out (new-space))
!(test (transform:await (transform &iso (take (job $x)) (add-atom &iso-out (open-got $x)))) ())
!(test (transform:await (transform &iso (take (job 2)) (add-atom &iso-out (exact-got 2)))) ())
!(test (size-atom (collapse (get-atoms (transform:waiting &iso)))) 2)

; Firing the open-pattern await (job $x) on (job 1) MUST leave (job 2) await intact (parked 2 -> 1)!
!(add-atom &iso (job 1))
!(let $_ (transform:drive)
   (test (size-atom (collapse (get-atoms (transform:waiting &iso)))) 1))
!(test (collapse (match &iso-out (open-got $x) $x)) (1))
!(test (collapse (match &iso-out (exact-got $x) $x)) ())

; Now adding (job 2) MUST wake the surviving 2nd await (parked 1 -> 0)!
!(add-atom &iso (job 2))
!(let $_ (transform:drive)
   (test (size-atom (collapse (get-atoms (transform:waiting &iso)))) 0))
!(test (collapse (match &iso-out (exact-got $x) $x)) (2))
!(test (collapse (get-atoms &iso)) ())

; ---- Re-verify user bare names still work after all transform:* activity -----

!(test (choose 100) (my-choice 100))
!(test (else kept safe) (my-else kept safe))
!(println! (TransformWaitingPrefixPassed))
