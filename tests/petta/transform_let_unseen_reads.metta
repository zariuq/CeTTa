; What a call reads inside a let is recorded, although the rule does not
; show it. An answer whose reads have changed is dropped, unless the same
; call gives it again. Conditions written as absent, unique or collect are
; checked by the reference in MeTTa as well.
!(import! &self (library lib_transform))
; A let that does something first (begin) is not evaluated again: what its
; results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Here the first firing withdraws the answers of the rest.
!(bind! &used (new-space))
!(bind! &free (new-space))
!(add-atoms &free ((job 1) (job 2) (job 3)))
(= (unused) (if (== (collapse (match &used (used $u) $u)) ()) (match &free (job $y) $y) (empty)))
!(one-only (transform &free (, (let $x (unused)) (take (job $x))) (used $x) &used)
   (length (collapse (get-atoms &free))) (length (collapse (get-atoms &used))))

; A call that writes is never asked twice. Its log has one line for each
; answer. Each answer rests on the one job that it has chosen.
!(bind! &logged (new-space))
!(bind! &log (new-space))
!(add-atoms &logged ((job 1) (job 2) (job 3)))
(= (next-logged) (match &logged (job $y) (let $_ (add-atom &log (asked $y)) $y)))
!(writes-once (length (collapse (transform &logged (, (let $x (next-logged)) (take (job $x))) (done $x))))
   (length (collapse (get-atoms &logged))) (sorted &log))

; Here an answer rests on all jobs, and only the first firing finds them all.
!(add-atoms &logged ((job 1) (job 2) (job 3)))
(= (some-logged) (let $all (collapse (match &logged (job $y) $y)) (let $_ (add-atom &log (found $all)) (superpose $all))))
!(rests-on-all (collapse (transform &logged (, (let $x (some-logged)) (take (job $x))) (done $x))) (sorted &logged)
   (length (collapse (get-atoms &log))))

; A space that is made meanwhile, and is empty again, is as empty as it was.
!(bind! &one (new-space))
!(still-empty (collapse (transform &one (let $x (let $_0 (begin) (superpose ((length (collapse (match &made (job $y) $y)))
                                                          (let $_ (add-atom &made (job 1)) (let $_ (remove-atom &made (job 1)) (empty)))))))
                                        (found $x))))
!(no-longer-empty (collapse (transform &one (let $x (let $_0 (begin) (superpose ((length (collapse (match &new (job $y) $y)))
                                                              (let $_ (add-atom &new (job 1)) (empty))))))
                                            (found $x))))
