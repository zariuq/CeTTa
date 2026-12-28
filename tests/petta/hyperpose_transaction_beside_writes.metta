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

; The writer may finish before the reader enters. No write can appear
; between the two reads. The outer transactions pin both endpoints.
!(transaction (count &bag (f $x)))
!(hyperpose ((transaction (let* (($before (count &bag (f $x)))
                                ($_ (wait 3000))
                                ($after (count &bag (f $y))))
                           (add-atom &bag (seen $before $after))))
             (progn (wait 1000) (add-atom &bag (f 1)))))
!(collapse (match &bag (seen $before $after) (- $after $before)))
!(transaction (count &bag (f $x)))
!(count &bag (f $x))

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
