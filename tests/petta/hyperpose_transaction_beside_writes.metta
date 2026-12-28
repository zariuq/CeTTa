; Transactions inside hyperpose branches compose cleanly with nested
; hyperpose, sibling writes, branch-local spaces, imports, dynamic equation
; definitions, newly named space rollback, and cooperative-mode errors.
(= (put $s $x) (add-atom $s (item $x)))
(= (all $s) (msort (collapse (match $s (item $x) $x))))
(= (bad $x) (+ $x a))
(= (err-tag $e) (case $e (((Error $kind $_) $kind) ($other $other))))

!(msort (collapse (hyperpose (
    (transaction (msort (collapse (hyperpose ((let $_ (add-atom &self (a 1)) 1)
                                              (let $_ (add-atom &self (a 2)) 2))))))
    (let $_ (add-atom &self (a 3)) 3)))))
!(msort (collapse (match &self (a $x) $x)))

!(msort (collapse (hyperpose (
    (transaction (let $s (new-space)
                   (let $t (new-space)
                     (let $_ (add-atom $t (c 1))
                       (let $_ (add-atom $s (d 1))
                         (append (collapse (match $s $y $y))
                                 (collapse (match $t $y $y))))))))
    (let $_ (+ 1 2) 3)))))

!(msort (collapse (hyperpose (
    (transaction (let $_ (import! &self fixtures/hyperpose_branch_data) (col)))
    (let $_ (add-atom &self (b 7)) 7)))))
!(col)
!(msort (collapse (match &self (b $x) $x)))

!(msort (collapse (hyperpose (
    (transaction (let $_ (add-atom &self (= (local-fn $x) (* $x 10))) (local-fn 2)))
    (let $_ (+ 1 1) 2)))))
!(local-fn 3)

!(collapse (hyperpose ((transaction (put bag 1)) (empty))))
!(all bag)
!(msort (collapse (hyperpose ((transaction (progn (put sack 1) (empty))) done))))
!(all sack)

!(msort (transaction (collapse (hyperpose (1 (Error made-up here) 3)))))
!(msort (transaction (collapse (hyperpose (1 (err-tag (catch (bad 2))) 3)))))
!(err-tag (catch (transaction (collapse (hyperpose (1 (bad 2) 3))))))

; While the body of a transaction, or an imported file, runs in one branch of
; hyperpose, another branch writes to the same space.  Both writes stand when
; both branches have ended, whichever ended first.
(= (wait $n) (if (== $n 0) done (wait (- $n 1))))
(= (count $space $pattern) (size-atom (collapse (match $space $pattern found))))

; Additions on both sides, equations among them.
!(hyperpose ((transaction (progn (add-atom &self (= (inside) 1)) (wait 3000) (add-atom &self (kept inside))))
             (progn (wait 1000) (add-atom &self (= (beside) 5)) (add-atom &self (kept beside)))))
!((inside) (beside) (msort (collapse (match &self (kept $x) $x))))

; Removals on both sides.
!(progn (add-atom &bag (a 1)) (add-atom &bag (a 1)) (add-atom &bag (b 1)) (add-atom &bag (c 1)))
!(hyperpose ((transaction (progn (remove-atom &bag (a 1)) (wait 3000) (add-atom &bag (d 1))))
             (progn (wait 1000) (remove-atom &bag (b 1)) (add-atom &bag (e 1)) (add-atom &bag (e 1)))))
!(msort (collapse (get-atoms &bag)))

; What was read stays as it was read: a transaction is one atomic step, so
; reading before and after a concurrent write observes either both before or
; both after (never a mixed view), and publishes exactly once.
(= (serializable-seen $list)
   (case $list ((((0 0)) true)
                (((1 1)) true)
                ($_ false))))
!((serializable-seen ((0 1)))
  (serializable-seen ((1 0)))
  (serializable-seen ((2 2)))
  (serializable-seen ())
  (serializable-seen ((0 0) (1 1))))
!(hyperpose ((transaction (let $n1 (count &bag (f $x))
                            (progn (wait 3000)
                                   (let $n2 (count &bag (f $x))
                                     (add-atom &bag (seen ($n1 $n2)))))))
             (progn (wait 1000) (add-atom &bag (f 1)))))
!(serializable-seen (collapse (match &bag (seen $pair) $pair)))
!(count &bag (f $x))

; The writer may finish before the reader enters. No write can appear
; between the two reads. The outer transactions pin both endpoints.
!(transaction (count &bag (f2 $x)))
!(hyperpose ((transaction (let* (($before (count &bag (f2 $x)))
                                ($_ (wait 3000))
                                ($after (count &bag (f2 $y))))
                           (add-atom &bag (seen2 $before $after))))
             (progn (wait 1000) (add-atom &bag (f2 1)))))
!(collapse (match &bag (seen2 $before $after) (- $after $before)))
!(transaction (count &bag (f2 $x)))

; Forced-order control: finishing before the insertion observes zero before
; insertion and publishes (0 0), followed by one (f0 1).
!(progn
   (transaction (let $n1 (count &bag (f0 $x))
                  (let $n2 (count &bag (f0 $x))
                    (add-atom &bag (seen0 ($n1 $n2))))))
   (add-atom &bag (f0 1)))
!((collapse (match &bag (seen0 $pair) $pair)) (count &bag (f0 $x)))

; A body that fails takes back its own writes only.
!(collapse (hyperpose ((transaction (progn (add-atom &bag (g 1)) (wait 3000) (empty)))
                       (progn (wait 1000) (add-atom &bag (h 1)) added))))
!((count &bag (g $x)) (count &bag (h $x)))

; Many facts of one head.
(= (fill $n) (if (== $n 0) filled (progn (add-atom &many (fact $n)) (fill (- $n 1)))))
!(fill 5000)
!(hyperpose ((transaction (progn (wait 3000) (remove-atom &many (fact 7)) (add-atom &many (fact inside))))
             (progn (wait 1000) (remove-atom &many (fact 8)) (add-atom &many (fact beside)))))
!((count &many (fact $x)) (count &many (fact 7)) (count &many (fact 8))
  (count &many (fact inside)) (count &many (fact beside)))

; A partial value keeps the type its arguments settled.
(: pair-of (-> $t $t (Pair $t)))
(: made (-> $t $t (Pair $t)))
(= (pair-of $x $y) (made $x $y))
!(hyperpose ((transaction (progn (wait 3000) (add-atom &values (one inside))))
             (progn (wait 1000) (let $p (pair-of 1) (add-atom &values (holds $p))))))
!(collapse (match &values (holds $p) ($p 2)))

; An imported file beside additions.
!(hyperpose ((import! &self hyperpose_import_beside_writes_lib)
             (progn (wait 1000) (add-atom &self (= (added-beside) 7)))))
!((from-the-file 1) (added-beside) (count &self (the-file-is $x)))

; An imported file that runs parallel branches and a nested import beside writes.
!(let $x (collapse (hyperpose ((import! &self hyperpose_import_nested_lib)
                               (progn (wait 1000) (add-atom &self (beside-nested ok))))))
   nested-done)
!((from-nested-import 1) (from-inner-import 1)
  (msort (collapse (match &self (written-nested $x) $x)))
  (msort (collapse (match &self (written-inner $x) $x)))
  (collapse (match &self (nested-saw $s) $s))
  (collapse (match &self (beside-nested $v) $v)))

; A failing import (with inner parallel writes) leaves sibling writes intact and
; rolls back only its own staged writes.
!(let $x (collapse (hyperpose ((catch (import! &self hyperpose_failing_import_beside_writes_lib))
                               (wait 1500) (wait 1500) (wait 1500) (wait 1500)
                               (wait 1500) (wait 1500) (wait 1500) (wait 1500)
                               (add-atom &self (kept-beside-fail 0))
                               (add-atom &self (kept-beside-fail 1))
                               (add-atom &self (kept-beside-fail 2))
                               (add-atom &self (kept-beside-fail 3))
                               (add-atom &self (kept-beside-fail 4))
                               (add-atom &self (kept-beside-fail 5))
                               (add-atom &self (kept-beside-fail 6))
                               (add-atom &self (kept-beside-fail 7))
                               (add-atom &self (kept-beside-fail 8))
                               (add-atom &self (kept-beside-fail 9))
                               (add-atom &self (kept-beside-fail 10))
                               (add-atom &self (kept-beside-fail 11)))))
   fail-done)
!((msort (collapse (match &self (kept-beside-fail $x) $x)))
  (count &self (fact-of-failing-import $x))
  (count &self (written-by-failing-branch $x)))
