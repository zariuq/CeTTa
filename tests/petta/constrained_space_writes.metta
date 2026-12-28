; Needs --profile extended: translatePredicate and add-atom-nodup.
; A live restriction cannot travel as an unrestricted occurrence.
!(repr (catch (let $_ (translatePredicate (dif $x a)) (add-atom &self (held $x)))))
!(repr (catch (let $_ (translatePredicate (dif $x $y)) (add-atom &self (both $x $y)))))
!(repr (catch (let True (#> $x 3) (add-atom-nodup &self (held $x)))))
!(collapse (match &self (held a) found))
!(collapse (match &self (both a a) found))
; Store a copied term together with its explicit condition. The
; constructor given is ordinary data. A query chooses when to call
; the condition in its own interpretation. Test both a predicate
; value with an explicit success result and a translated goal, whose
; success we observe both directly and with an explicit true result.
!(let* (($_ (translatePredicate (dif $x a)))
        ($_ (translatePredicate (copy_term (held $x) $value $goals))))
   (add-atom &self (given $value $goals)))
!(collapse (match &self (given (held a) ($goal)) (callPredicate $goal)))
!(collapse (match &self (given (held b) ($goal)) (callPredicate $goal)))
!(collapse (match &self (given (held a) ($goal)) (let $_ (translatePredicate (call $goal)) true)))
!(collapse (match &self (given (held b) ($goal)) (let $_ (translatePredicate (call $goal)) true)))
!(collapse (match &self (given (held a) ($goal)) (translatePredicate (call $goal))))
!(collapse (match &self (given (held b) ($goal)) (translatePredicate (call $goal))))

; Filtering is part of selecting the firing. It precedes absence,
; counts, choice, and every take. Stored duplicates stay distinct.
!(import! &self (library lib_transform))
!(bind! &rows (new-space))
!(add-atoms &rows ((job 1) (job ann) (job 5) (job 7) (job 5)))
!(collapse (let True (#> $x 3) (transform &rows (read (job $x)) (ok $x))))
!(collapse (let True (#> $x 6) (transform &rows (unique (job $x)) (one $x))))
!(collapse (let True (#> $x 7) (transform &rows (absent (job $x)) absent)))
!(collapse (let True (#> $x 3) (transform &rows (collect (job $x) $v) (kept $v))))
!(collapse (let True (#> $x 3) (transform &rows (once (job $x)) (first-hit $x))))
!(collapse (let True (#> $x 3) (transform &rows (all (job $x)) (all-of $x))))
!(collapse (let True (#> $x $y)
              (transform &rows (, (read (job $x)) (read (job $y))) (pair $x $y))))
!(collapse (let $z (#+ $x 1)
              (transform &rows (read (job $x)) (succ $x $z))))
!(collapse (let $_ (translatePredicate (dif $x 5))
              (transform &rows (read (job $x)) (other $x))))

; A hidden restriction on another coordinate can still block a
; closed output. Nothing from this firing may have been published.
!(repr (catch (let True (#> $x $y)
                 (collapse (transform &rows (take (job $x)) done &rows)))))
!(collapse (get-atoms &rows))
!(repr (catch (let True (#> $x 3)
                 (collapse (transform &rows (take (job 1)) (, started (kept $x)) &rows)))))
!(collapse (get-atoms &rows))
!(collapse (let True (#> $x 3) (transform &rows (take (job $x)) (kept $x) &rows)))
!(collapse (get-atoms &rows))

; A predicate may inspect an open argument before another producer
; supplies its value. A check must still reject nonmembers afterwards.
!(collapse (let True (#> $x 3)
    (let $_ (translatePredicate (var $x)) (let $x (superpose (1 ann 4 5)) $x))))
!(collapse (let True (#> $x 3)
    (let $_ (translatePredicate (dif $x 5)) (let $x (superpose (1 ann 4 5)) $x))))
!(let* ((True (#> $x 3))
        ($_ (translatePredicate (copy_term (large $x) $value $goals))))
   (add-atom &self (entry $value $goals)))
!(collapse (match &self (entry (large 2) ($goal)) (callPredicate $goal)))
!(collapse (match &self (entry (large 5) ($goal)) (callPredicate $goal)))
!(collapse (match &self (entry (large 2) ($goal)) (let $_ (translatePredicate (call $goal)) true)))
!(collapse (match &self (entry (large 5) ($goal)) (let $_ (translatePredicate (call $goal)) true)))
!(collapse (match &self (entry (large 2) ($goal)) (translatePredicate (call $goal))))
!(collapse (match &self (entry (large 5) ($goal)) (translatePredicate (call $goal))))
!(collapse (let* ((True (#> $x 3))
                 (True (#< $y 6))
                 ($_ (translatePredicate (var $x)))
                 ($_ (translatePredicate (var $y)))
                 ($x $y)
                 ($x (superpose (2 3 4 5 6 7)))) $x))

!(bind! &handoff (new-space))
!(add-atoms &handoff ((offer 1) (offer ann) (offer 5) (offer 7)))
!(collapse (let True (#> $x 3)
             (let $_ (translatePredicate (dif $x 7))
               (transform &handoff (take (offer $x)) (accepted $x) &handoff))))
!(collapse (get-atoms &handoff))
!(collapse (let True (#\= $x 1)
             (let $_ (translatePredicate (var $x))
               (transform &handoff (read (offer $x)) (allowed $x)))))

; A translated goal binds its arguments and leaves one new result
; variable per proof. Calling an explicit Predicate returns true.
!(collapse (translatePredicate (between 1 3 $x)))
!(collapse (callPredicate (Predicate (var $x))))

; Domain unions, repeated handoffs and a second restriction on the
; same key. Rejecting a candidate cannot prune its successors.
!(bind! &choices (new-space))
!(add-atoms &choices ((offer ann) (offer -5) (offer 1) (offer 3) (offer 4)
                      (offer 5) (offer 6) (offer 3) (offer 9)))
!(collapse (let* ((True (#> $x 0)) (True (#< $x 7)) (True (#\= $x 4))
                 ($_ (translatePredicate (var $x)))
                 ($_ (translatePredicate (var $x))))
    (transform &choices (read (offer $x)) (picked $x))))
!(collapse (let* ((True (#\= $x 4)) ($_ (translatePredicate (var $x))))
    (let $x (superpose (ann -1 4 5 1.5 9)) $x)))
!(collapse (let* ((True (#> $x 0)) (True (#< $x 7))
                 (True (#\= $x 4)) ($_ (translatePredicate (dif $x 3))))
   (transform &choices (take (offer $x)) (winner $x) &choices)))
!(collapse (get-atoms &choices))

; A posted range rejects a later ill-sorted choice. An explicit fresh
; predicate keeps its own error contract.
!(collapse (let True (#< $x -3)
    (let $_ (translatePredicate (var $x)) (let $x (superpose (ann -10 -4 -3 0)) $x))))
!(collapse (let True (#\= $x 1)
    (let $_ (translatePredicate (var $x)) (let $x (superpose (0 1 2 ann 2)) $x))))
!(collapse (let* ((True (#> $x -3))
                 (True (#< $x 2))
                 ($_ (translatePredicate (var $x)))
                 ($x (superpose (-3 -2 ann -1 0 1 2)))) $x))
!(collapse (let True (#> $x 9223372036854775807)
    (let $_ (translatePredicate (var $x)) (let $x (superpose (9223372036854775807 9223372036854775808 ann)) $x))))
!(repr (catch (#> ann 3)))
