; The alternatives of a call are tried in turn until one comes to a cut.  So
; an answer rests on what the alternatives before it read while a cut was
; still to come, since that cut would have dropped it.  What they read with
; none to come is no condition of it.
!(import! &self (library lib_transform))
; Each let here does something first (begin). So it is not evaluated again, and
; what its results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))
!(bind! &rules (new-space))
!(bind! &box (new-space))
(= (start $items) (let* (($_ (change-state! clock 0))
                         ($_ (collapse (match &box $item (remove-atom &box $item))))
                         ($_ (add-atoms &box $items))) ready))
(= (contents) (msort (collapse (get-atoms &box))))

; The items of a list before the one that comes to the cut.
(= (a-b-or-seven) (let $x (superpose ((match &box (a $y) $y) (match &box (b $y) $y) 7)) (let $_ (cut) $x)))
!(start ())
!(first-item-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((a-b-or-seven) (let $_ (add-atom &box (a 1)) (empty)))))) (done $v))))
!(start ())
!(second-item-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((a-b-or-seven) (let $_ (add-atom &box (b 1)) (empty)))))) (done $v))))
!(start ())
!(neither-item (collapse (transform &rules (let $v (let $_ (begin) (superpose ((a-b-or-seven) (let $_ (add-atom &box (c 1)) (empty)))))) (done $v))))

; The atoms of a match before the one that passes a test, which reads.
(= (good $x) (match &box (ok $x) $x))
(= (first-good) (let $x (match &box (item $y) $y) (let $z (good $x) (let $_ (cut) $z))))
!(start ((item 1) (item 2) (ok 2)))
!(first-passes-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((first-good) (let $_ (add-atom &box (ok 1)) (empty)))))) (done $v))))
!(start ((item 1) (item 2) (ok 2)))
!(another-passes-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((first-good) (let $_ (add-atom &box (ok 3)) (empty)))))) (done $v))))

; After the cut every alternative stands for itself, as without one.
(= (cut-first) (let $_ (cut) (match &box (item $y) $y)))
(= (cut-between) (let $x (match &box (item $y) $y) (let $_ (cut) (superpose ($x (match &box (known $z) $z) 5)))))
!(start ((item 1) (item 2)))
!(one-of-them-goes (collapse (transform &rules (let $v (let $_ (begin) (superpose ((cut-first) (let $_ (remove-atom &box (item 1)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(others-read-in-vain (collapse (transform &rules (let $v (let $_ (begin) (superpose ((cut-between) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))

; A branch without a cut has none to come.
(= (cut-if-positive $n) (let $x (match &box (item $y) $y) (if (> $n 0) (let $_ (cut) $x) (superpose ((match &box (known $z) $z) $x)))))
!(start ((item 1) (item 2)))
!(branch-without (collapse (transform &rules (let $v (let $_ (begin) (superpose ((cut-if-positive 0) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(branch-with (collapse (transform &rules (let $v (let $_ (begin) (superpose ((cut-if-positive 1) (let $_ (remove-atom &box (item 2)) (empty)))))) (done $v))))

; Two cuts: until the second one, what is tried after the first still counts.
(= (two-cuts) (let $x (match &box (a $y) $y) (let $_ (cut) (let $z (superpose ((match &box (b $w) $w) $x)) (let $_2 (cut) $z)))))
!(start ((a 1) (a 2)))
!(before-the-second (collapse (transform &rules (let $v (let $_ (begin) (superpose ((two-cuts) (let $_ (add-atom &box (b 5)) (empty)))))) (done $v))))
!(start ((a 1) (a 2)))
!(dropped-by-the-first (collapse (transform &rules (let $v (let $_ (begin) (superpose ((two-cuts) (let $_ (remove-atom &box (a 2)) (empty)))))) (done $v))))

; The cut can stand in the code that called the equations.
(= (known-g) (match &box (known $x) $x))
(= (known-g) 7)
(= (first-of-g) (let $v (known-g) (let $_ (cut) $v)))
!(start ())
!(in-the-caller (collapse (transform &rules (let $v (let $_ (begin) (superpose ((first-of-g) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(in-the-caller-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((first-of-g) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))
!(start ())
!(no-cut-in-the-caller (collapse (transform &rules (let $v (let $_ (begin) (superpose ((known-g) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))

; A call that returned has no cut to come, and a function that has none can
; call one that does.
(= (cuts-and-returns) (let $_ (cut) 1))
(= (then-a-choice) (let $_ (cuts-and-returns) (superpose ((match &box (known $y) $y) 7))))
(= (known-or-seven) (let $x (superpose ((match &box (known $y) $y) 7)) (let $_ (cut) $x)))
(= (one-more) (let $x (known-or-seven) (+ $x 1)))
(= (called-twice) (let $x (known-or-seven) (let $y (one-more) ($x $y))))
!(start ())
!(after-it-returned (collapse (transform &rules (let $v (let $_ (begin) (superpose ((then-a-choice) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(called-from-another (collapse (transform &rules (let $v (let $_ (begin) (superpose ((one-more) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(called-from-another-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((called-twice) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))
!(start ((item 1)))
!(beside-the-call (collapse (transform &rules (let $v (let $_ (begin) (superpose ((known-or-seven) (match &box (item $y) $y) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))

; What an alternative before it wrote belongs to the answer too: it read back
; its own value, and a change after that finds the answer given.  Without a
; cut the value it read is another's, and is gone.
(= (tick) (let $n (get-state clock) (let $_ (change-state! clock (+ $n 1)) $n)))
(= (ticks-then-reads) (let $x (superpose ((let $_ (tick) (empty)) (get-state clock))) (let $_ (cut) $x)))
(= (ticks-beside) (superpose ((let $_ (tick) (empty)) (get-state clock))))
!(start ())
!(written-by-it (collapse (transform &rules (let $v (let $_ (begin) (superpose ((ticks-then-reads) (let $_ (tick) (empty)))))) (done $v))))
!(start ())
!(written-by-another (collapse (transform &rules (let $v (let $_ (begin) (superpose ((ticks-beside) (let $_ (tick) (empty)))))) (done $v))))

; An error ends the search inside a catch, as a cut does.
(= (raises-at $n) (if (== (get-state clock) $n) (/ 1 0) (empty)))
(= (raises-at $n) 7)
(= (caught $answer) (case $answer (((Error $a $b) error) ($v $v))))
!(start ())
!(no-error-yet (collapse (transform &rules (let $v (let $_ (begin) (superpose ((caught (catch (raises-at 5))) (let $_ (change-state! clock 5) (empty)))))) (done $v))))
!(start ())
!(no-error-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((caught (catch (raises-at 5))) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))
!(start ())
!(no-catch (collapse (transform &rules (let $v (let $_ (begin) (superpose ((raises-at 5) (let $_ (change-state! clock 5) (empty)))))) (done $v))))
(= (known-or-error) (catch (superpose ((let $x (match &box (known $y) $y) (let $_ (cut) $x)) (/ 1 0)))))
!(start ())
!(the-error-itself (collapse (transform &rules (let $v (let $_ (begin) (superpose ((caught (known-or-error)) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(the-error-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((caught (known-or-error)) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))

; An error in a call through a variable fails that path only.
(= (bad $x) (if (== (get-state clock) 0) (/ $x 0) $x))
(= (fine $x) (+ $x 1))
(= (applied) (let $f (superpose (bad fine)) ($f 1)))
!(start ())
!(failed-by-itself (collapse (transform &rules (let $v (let $_ (begin) (superpose ((applied) (let $_ (change-state! clock 5) (empty)))))) (done $v))))

; Each item of a mapped list has a body of its own.
(= (mapped) (map-atom (1 2) $i (let $x (superpose ((match &box (known $i $y) $y) 7)) (let $_ (cut) $x))))
!(start ())
!(an-item-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((mapped) (let $_ (add-atom &box (known 1 3)) (empty)))))) (done $v))))
!(start ())
!(no-item (collapse (transform &rules (let $v (let $_ (begin) (superpose ((mapped) (let $_ (add-atom &box (known 3 3)) (empty)))))) (done $v))))

; Branches run in turn here, and the cut drops those left.
(= (branches) (let $x (hyperpose ((match &box (known $y) $y) 7)) (let $_ (cut) $x)))
!(start ())
!(a-branch-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((branches) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(no-branch (collapse (transform &rules (let $v (let $_ (begin) (superpose ((branches) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))

; A transform before the cut is free to choose which match fires, but a
; firing whose answer came to nothing counts, and when no match is left, so
; do those that were refused.
(= (taken) (let $x (transform &box (take (item $y)) $y) (let $_ (cut) $x)))
(= (taken-good) (let $x (transform &box (take (item $y)) $y) (let $z (good $x) (let $_ (cut) $z))))
!(start ((item 1) (item 2)))
!(first-firing (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))) (contents))
!(start ((item 1) (item 2) (ok 2)))
!(first-would-do-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken-good) (let $_ (add-atom &box (ok 1)) (empty)))))) (done $v))) (contents))
!(start ((item 1) (item 2) (ok 2)))
!(second-firing (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken-good) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))) (contents))
(= (taken-in-time) (let $x (transform &box (, (take (item $y)) (let $w (if (== (get-state clock) 5) ok (empty)))) $y) (let $_ (cut) $x)))
(= (taken-in-time) 7)
!(start ((item 1)))
!(refused-then (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken-in-time) (let $_ (change-state! clock 5) (empty)))))) (done $v))))
!(start ((item 1)))
!(not-listed-then (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken-in-time) (let $_ (add-atom &box (item 2)) (empty)))))) (done $v))))
!(start ((item 1)))
!(refused-anyway (collapse (transform &rules (let $v (let $_ (begin) (superpose ((taken-in-time) (let $_ (add-atom &box (known 2)) (empty)))))) (done $v))))

; So does each part of a comma template, and each answer of a let.
(= (part-good) (let $x (transform &box (take (pair $a $b)) (, $a $b)) (let $z (good $x) (let $_ (cut) $z))))
(= (branch-good) (let $x (transform &box (, (read (item $y)) (let $w (superpose (1 2)))) $w) (let $z (good $x) (let $_ (cut) $z))))
!(start ((pair 1 2) (ok 2)))
!(first-part-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((part-good) (let $_ (add-atom &box (ok 1)) (empty)))))) (done $v))))
!(start ((pair 1 2) (ok 2)))
!(second-part (collapse (transform &rules (let $v (let $_ (begin) (superpose ((part-good) (let $_ (add-atom &box (ok 3)) (empty)))))) (done $v))))
!(start ((item 1) (ok 2)))
!(first-answer-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((branch-good) (let $_ (add-atom &box (ok 1)) (empty)))))) (done $v))))
!(start ((item 1) (ok 2)))
!(second-answer (collapse (transform &rules (let $v (let $_ (begin) (superpose ((branch-good) (let $_ (add-atom &box (ok 3)) (empty)))))) (done $v))))

; get-atoms finds all its atoms before the first is tried. An answer made from a later one rests, as with match, on what
; the alternatives before it have read, and then on all that was listed.
(= (count-up) (let $n (get-state clock) (let $m (+ $n 1) (let $_ (change-state! clock $m) $m))))
(= (listed-good) (let $x (get-atoms &box) (let $z (good $x) (let $_ (cut) $z))))
(= (taken-away $item) (let $_ (remove-atom &box $item) (empty)))
!(start ((item 1) (item 2) (ok (item 2))))
!(listed-passes-now (collapse (transform &rules (let $v (let $_ (begin) (superpose ((listed-good) (let $_ (add-atom &box (ok (item 1))) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(counts-in-a-catch (collapse (transform &rules (let $v (let $_ (begin) (catch (let $x (get-atoms &box) (count-up))))) (done $v))))
!(start ((item 1) (item 2)))
!(one-more-listed (collapse (transform &rules (let $v (let $_ (begin) (catch (superpose ((let $x (get-atoms &box) (count-up)) (let $_ (add-atom &box (item 3)) (empty))))))) (done $v))))
!(start ((item 1) (item 2)))
!(first-taken-away (collapse (transform &rules (let $v (let $_ (begin) (catch (superpose ((let $x (get-atoms &box) (count-up)) (taken-away (item 1))))))) (done $v))))
!(start ((item 1) (item 2)))
!(without-a-catch (collapse (transform &rules (let $v (let $_ (begin) (superpose ((let $x (get-atoms &box) (count-up)) (taken-away (item 1)))))) (done $v))))
