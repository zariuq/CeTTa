; Who takes the first answer and asks for no other goes on from the path of
; that answer. An alternative tried before it counts as well when it had read
; or written something, since it could have been the one to answer.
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

; It rests on the one atom it took, and not on the others that are there.
!(start ((item 1) (item 2)))
!(then-one-more (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (match &box (item $x) $x)) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(then-another-goes (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (match &box (item $x) $x)) (let $_ (remove-atom &box (item 2)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(then-it-goes (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (match &box (item $x) $x)) (let $_ (remove-atom &box (item 1)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(first-of-all (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (get-atoms &box)) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))))

; A test that only computes leaves nothing behind.
!(start ((item 1) (item 2) (item 3)))
!(first-that-passes (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (let $x (match &box (item $y) $y) (if (> $x 1) $x (empty)))) (let $_ (remove-atom &box (item 1)) (empty)))))) (done $v))))
!(start ())
!(nothing-looked-at (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((empty) (get-state clock)))) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))))

; An alternative that looked for something in vain could find it now.
!(start ())
!(looked-in-vain (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((match &box (known $x) $x) 7))) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(looked-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((match &box (known $x) $x) 7))) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))
!(start ())
!(asked-and-refused (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((if (== (get-state clock) 5) 6 (empty)) 7))) (let $_ (change-state! clock 5) (empty)))))) (done $v))))
!(start ())
!(wrote-and-failed (collapse (transform &rules (let $v (once (superpose ((let $_ (add-atom &box (known 5)) (empty)) (match &box (known $x) $x))))) (done $v))) (contents))

; A transform is free to choose which of its matches fires.
!(start ((item 1) (item 2)))
!(first-firing (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (transform &box (take (item $x)) $x)) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))) (contents))
!(start ())
!(no-firing (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((transform &box (take (known $x)) $x) 7))) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(no-firing-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((once (superpose ((transform &box (take (known $x)) $x) 7))) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))

; A cut keeps the present alternative of the goals before it.
(= (pick) (let $x (match &box (item $y) $y) (let $_ (cut) $x)))
(= (known-or-seven) (let $x (superpose ((match &box (known $y) $y) 7)) (let $_ (cut) $x)))
!(start ((item 1) (item 2)))
!(cut-then-one-more (collapse (transform &rules (let $v (let $_ (begin) (superpose ((pick) (let $_ (add-atom &box (item 9)) (empty)))))) (done $v))))
!(start ((item 1) (item 2)))
!(cut-then-it-goes (collapse (transform &rules (let $v (let $_ (begin) (superpose ((pick) (let $_ (remove-atom &box (item 1)) (empty)))))) (done $v))))
!(start ())
!(cut-looked-in-vain (collapse (transform &rules (let $v (let $_ (begin) (superpose ((known-or-seven) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(cut-looked-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((known-or-seven) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))

; A later equation answers only because no earlier one came to its cut.
(= (stored-or-seven) (let $x (match &box (known $y) $y) (let $_ (cut) $x)))
(= (stored-or-seven) 7)
!(start ())
!(cut-not-reached (collapse (transform &rules (let $v (let $_ (begin) (superpose ((stored-or-seven) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
!(start ())
!(cut-not-reached-elsewhere (collapse (transform &rules (let $v (let $_ (begin) (superpose ((stored-or-seven) (let $_ (add-atom &box (item 3)) (empty)))))) (done $v))))
!(start ((known 4)))
!(cut-reached (collapse (transform &rules (let $v (let $_ (begin) (superpose ((stored-or-seven) (let $_ (add-atom &box (known 3)) (empty)))))) (done $v))))
