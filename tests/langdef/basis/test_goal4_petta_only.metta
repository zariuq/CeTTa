; PeTTa-specific live Goal 4 checks:
;   - `once` tries nothing after its answer (skips infinite Loop and later space writes).
;   - Unchosen `if` arm (both True and non-True `(Red)`) never runs Loop or writes.
;   - Error ends the whole search in PeTTa (`catch` of `superpose (1 (+ 1 foo) 3)`
;     never produces `3`; `catch` of `let $x (superpose (1 2)) ...` never produces `2`;
;     error before a later branch write never writes; `catch` delimits outer search).
!(import! &self system)

(= (check-eq $name $got $expected)
   (if (== $got $expected)
       (println! (PASS $name))
       (let $_ (println! (FAIL $name got $got expected $expected))
         (system:exit 1))))

(= (loop) (loop))
(= (is-err? $x)
   (case $x
     (((Error $_a $_b) True)
      ($_ False))))

; 1. `once` tries nothing after its answer (neither Loop nor space write!)
!(check-eq petta-once-skips-loop
   (collapse (once (superpose (red (loop))))) (red))

!(let $s (new-space)
   (let $r (collapse (once (superpose (red (progn (add-atom $s never) blue)))))
     (check-eq petta-once-skips-later-write
       (and (== $r (red)) (== (collapse (get-atoms $s)) ())) True)))

; 2. Unchosen `if` arm never runs (True skips Loop & write; non-True skips then-branch write)
!(check-eq petta-if-true-skips-loop
   (collapse (if True red (loop))) (red))

!(let $s (new-space)
   (let $r (collapse (if (red) (progn (add-atom $s never) red) blue))
     (check-eq petta-if-nonbool-skips-then-write
       (and (== $r (blue)) (== (collapse (get-atoms $s)) ())) True)))

; 3. Write stays even if branch fails afterwards (progn + collapse)
!(let $s (new-space)
   (let $r (collapse (progn (add-atom $s kept) (empty)))
     (check-eq petta-progn-write-stays-on-fail
       (and (== $r ()) (== (collapse (get-atoms $s)) (kept))) True)))

; 4. Error ends the whole search in PeTTa (`3` NEVER runs; `$x = 2` NEVER runs; write NEVER runs!)
!(let $bag (collapse (catch (superpose (1 (+ 1 foo) 3))))
   (let ($a $rest) (decons-atom $bag)
     (let ($b $tail) (decons-atom $rest)
       (check-eq petta-error-ends-superpose-never-3
         (and (== $a 1) (and (is-err? $b) (== $tail ()))) True))))

!(let $bag (collapse (catch (let $x (superpose (1 2)) (if (== $x 1) (+ 1 foo) $x))))
   (let ($a $tail) (decons-atom $bag)
     (check-eq petta-error-ends-let-never-2
       (and (is-err? $a) (== $tail ())) True)))

!(let $s (new-space)
   (let $bag (collapse (catch (superpose ((+ 1 foo) (progn (add-atom $s never) 3)))))
     (let ($a $tail) (decons-atom $bag)
       (check-eq petta-error-skips-later-write
         (and (is-err? $a) (and (== $tail ()) (== (collapse (get-atoms $s)) ()))) True))))

; 5. `catch` delimits the error so an OUTER alternative `3` DOES run!
!(let $bag (collapse (superpose ((catch (+ 1 foo)) 3)))
   (let ($a $rest) (decons-atom $bag)
     (let ($b $tail) (decons-atom $rest)
       (check-eq petta-catch-delimits-outer-3
         (and (is-err? $a) (and (== $b 3) (== $tail ()))) True))))

!(println! (GOAL_4_PETTA_LIVE_PASSED))
