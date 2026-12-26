; The examples of docs/transform.txt.
!(import! &self (library lib_transform))
!(bind! &desk (new-space))
!(add-atom &desk (job 1))
!(add-atom &desk (job 2))
!(collapse (transform &desk (take (job $n)) (done $n)))
!(collapse (match &desk (job $n) $n))

; A transform is an atom: it lies in a space, is matched there, and runs then.
!(bind! &shelf (new-space))
!(add-atom &shelf (keep (transform &desk (take (job $n)) (done $n))))
!(add-atom &desk (job 7))
!(kept (collapse (match &shelf (keep $t) $t)))
!(kept-again (collapse (match &shelf (keep $t) $t)))

; The parts of a pattern.
!(add-atom &desk (pair 1 2))
!(add-atom &desk (pair 1 2))
!(add-atom &desk (late 2))
!(two-to-read-and-take (collapse (transform &desk (, (read (pair $a $b)) (take (pair $a $b))) (took $a $b))) (collapse (match &desk (pair $a $b) one)))
!(all-stays (collapse (transform &desk (, (all (read (pair $a $b))) (take (pair 1 2))) no)))
!(conditions (collapse (transform &desk (, (absent (, (job $n) (late $n))) (unique (late $m)) (collect (late $k) $all)) ($m $all))))
!(nothing-read (collapse (transform &desk () once-only)))
!(space-from-a-part (collapse (transform &shelf (, (let $where &desk) (read $where (late $n))) $n)))

!(add-atom &desk (job 3))
!(bind! &done (new-space))
!(transform &desk (take (job $n)) (done $n) &done)
!(collapse (get-atoms &done))

(= (grade 7) True)
(= (grade 8) True)
!(collapse (transform &desk (let True (grade $x)) (out $x)))
!(collapse (transform &desk (, (let True (grade $x)) (let True (> $x 7))) (out $x)))

!(bind! &room (new-space))
!(add-atom &room (guest ann))
!(add-atom &room (guest ben))
!(collapse (transform &room (, (guest $who) (absent (host $x))
                               (let $_ (add-atom &room (host $who))))
                            (hosts $who)))
