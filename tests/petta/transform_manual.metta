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
!(kept (collapse (match &shelf (keep $t) (eval $t))))
!(kept-again (collapse (match &shelf (keep $t) (eval $t))))

; The parts of a pattern.
!(add-atoms &desk ((s b) (s $x) (pair 1 2) (pair 1 2) (late 2)))
!(two-to-read-and-take (collapse (transform &desk (, (read (pair $a $b)) (take (pair $a $b))) (took $a $b))) (collapse (match &desk (pair $a $b) one)))
!(all-stays (collapse (transform &desk (, (all (read (pair $a $b))) (take (pair 1 2))) no)))
!(conditions (collapse (transform &desk (, (absent (, (job $n) (late $n))) (unique (late $m)) (collect (late $k) $all)) ($m $all))))
!(nothing-read (collapse (transform &desk () once)))
!(space-from-a-part (collapse (transform &shelf (, (let $where &desk) (read $where (late $n))) $n)))

!(add-atom &desk (job 3))
!(bind! &done (new-space))
!(transform &desk (take (job $n)) (done $n) &done)
!(collapse (get-atoms &done))

(= (grade 7) True)
(= (grade 8) True)
!(collapse (transform &desk (let True (grade $x)) (out $x)))
!(collapse (transform &desk (, (let True (grade $x)) (let True (> $x 7))) (out $x)))
(= (side U) result)
(= (side V) result)
!(either-side (collapse (transform &desk (let (side $x) result) $x)))

!(bind! &room (new-space))
!(add-atom &room (guest ann))
!(add-atom &room (guest ben))
!(collapse (transform &room (, (guest $who) (absent (host $x))
                               (let $_ (add-atom &room (host $who))))
                            (hosts $who)))

!(bind! &jobs (new-space))
!(add-atoms &jobs ((job a) (job b) (pair p)))
(= (ticket) 1)
(= (draw) (let $n (ticket)
   (let $_ (remove-atom &self (= (ticket) $n)) (let $m (+ $n 1)
   (let $_ (add-atom &self (= (ticket) $m)) $n)))))
!(collapse (transform &jobs (, (job $x) (let $i (draw))) (got $x $i)))
!(collapse (transform &jobs (, (pair $x) (let $i (draw)) (let $j (draw))) (got $x $i $j)))
!(change-state! c 1)
!(collapse (transform &jobs (, (job $x) (let $n (get-state c)) (let $_ (change-state! c (+ $n 1)))) (got $x $n)))

; Two lets that take one place each.
!(bind! &hall (new-space))
!(add-atoms &hall ((free 1) (free 2) (free 3)))
(= (place) (let $all (collapse (match &hall (free $n) $n)) (let $n (car-atom $all) (let $_ (remove-atom &hall (free $n)) $n))))
!(two-places (collapse (transform &jobs (, (pair $x) (let $a (place)) (let $b (place))) (sit $x $a $b))))

; A check in a let of its own.  Another result of the last let takes back what it has found.
(= (allowed a) True)
(= (allowed b) True)
(= (withdraw $x) (let $_ (remove-atom &self (= (allowed $x) True)) (empty)))
!(bind! &notes (new-space))
!(check-by-itself (collapse (transform &jobs (, (job $x) (let True (allowed $x)) (let $_ (add-atom &notes (note $x))) (let $y (superpose (1 (withdraw $x))))) (fired $x))))

!(change-state! c 0)
!(second-path-replaces (collapse (transform &jobs (let $v (superpose ((get-state c) (let $u (change-state! c 7) (empty))))) $v)))
(= (tick) (let $n (get-state c) (let $m (+ $n 1) (let $_ (change-state! c $m) $m))))
!(change-state! c 0)
!(three-ticks (collapse (transform &jobs (let $v (superpose ((tick) (tick) (tick)))) $v)))
