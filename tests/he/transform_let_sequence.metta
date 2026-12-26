; The premises of a rule are asked one after another, and the path of an
; answer goes on from one to the next. A later premise can replace what an
; earlier one has read, and it can read what an earlier one has written.
!(import! &self (library lib_transform))
!(bind! &rules (new-space))
!(bind! &box (new-space))
!(bind! &clock (new-state 0))
(= (set! $state $value) (let $r (change-state! $state $value) $value))
(= (tick) (let $n (get-state &clock) (set! &clock (+ $n 1))))
(= (empty! $space) (collapse (match $space $item (remove-atom $space $item))))
(= (start $jobs $items) (let* (($s (set! &clock 0))
                               ($r (empty! &rules)) ($j (add-atoms &rules $jobs))
                               ($b (empty! &box)) ($i (add-atoms &box $items))) ready))

; The second premise replaces the very time that the first has read.
!(start () ())
!(read-then-tick (collapse (transform &rules (, (let $a (get-state &clock)) (let $b (tick))) (done $a $b))))

; A time that the path has set itself is no condition.
!(start () ())
!(tick-then-read (collapse (transform &rules (, (let $a (tick)) (let $b (get-state &clock))) (done $a $b))))

; Another path may set it again: what this one has read was its own.
!(start () ())
!(own-time-set-again (collapse (transform &rules (let $a (superpose ((let $t (tick) (get-state &clock)) (let $u (tick) (empty))))) (done $a))) (get-state &clock))

; The first of two ticks replaces the time that was read before them. For the
; second it is over.
!(start () ())
!(two-ticks (collapse (transform &rules (, (let $a (get-state &clock)) (let $b (superpose ((tick) (tick))))) (done $a $b))))

; A premise is asked again then, and stands if it still gives its answer. What
; it had read on the way to it does not matter.
!(start () ())
!(asked-again (collapse (transform &rules (, (let $a (let $n (get-state &clock) (< $n 5))) (let $b (superpose ((tick) (tick))))) (done $a $b))))

; Both premises read the time, and each has to stand.
!(start () ())
!(both-read (collapse (transform &rules (, (let $a (< (get-state &clock) 5)) (let $b (superpose ((get-state &clock) (let $_ (tick) (empty)))))) (done $a $b))))

; The changes for one stored job are made before the next is taken up. Jobs
; that the rule meets after the premise share its answer.
!(start ((job a) (job b) (job c)) ())
!(numbered (collapse (transform &rules (, (take (job $j)) (let $n (tick))) (done $j $n))) (collapse (get-atoms &rules)))
!(start ((job a) (job b)) ())
!(same-number (collapse (transform &rules (, (let $n (tick)) (take (job $j))) (done $j $n))) (collapse (get-atoms &rules)))

; An atom that the match has put into the box itself is there for all.  Where the
; match has asked about it, it counts when another path removes it.
!(start () (other))
!(own-atom-asked (collapse (transform &rules (, (let $before (let $all (collapse (get-atoms &box)) (size-atom $all)))
                                          (let $b (superpose ((let $_ (add-atom &box (item 1)) (match &box (item $x) $x))
                                                              (let $_ (remove-atom &box (item 1)) (empty))))))
                                       (done $before $b))))
!(start () (other))
!(own-atom-not-asked (collapse (transform &rules (, (let $before (let $all (collapse (match &box other here)) (size-atom $all)))
                                          (let $b (superpose ((let $_ (add-atom &box (item 1)) 1)
                                                              (let $_ (remove-atom &box (item 1)) (empty))))))
                                       (done $before $b))))

; A function's matches belong to the path of its caller.
(= (some-item) (match &box (item $x) $x))
!(start () ((item 1) (item 2) (item 3)))
!(through-a-function (collapse (transform &rules (let $v (let $x (some-item) (let $_ (remove-atom &box (item $x)) $x))) (done $v))) (collapse (get-atoms &box)))

; Code that writes is never asked twice, also when it writes in an argument.
(= (last-of $x $y) $y)
!(start () ())
!(writes-in-an-argument (collapse (transform &rules (let $v (superpose ((last-of (let $_ (add-atom &box (item 1)) 1) (get-state &clock)) (let $_ (tick) (empty))))) (done $v))) (collapse (get-atoms &box)))

; Evaluation reads the equations and declarations of its space. A fact that
; another path notes there changes neither.
(= (note $x) (let $_ (add-atom &self (noted $x)) $x))
!(start () ())
!(facts (collapse (transform &rules (let $v (note (superpose (1 2 3)))) (done $v))))
(= (known) 1)
!(equation-removed (collapse (transform &rules (let $v (superpose ((known) (let $_ (remove-atom &self (= (known) 1)) (empty))))) (done $v))))

; The same for a program that is not the rule's own.
!(bind! &program (new-space))
!(add-atom &program (= (f) 1))
!(facts-there (collapse (transform &rules (let $v (superpose ((evalc (f) &program) (let $_ (add-atom &program (fact)) (empty))))) (done $v))))
!(equation-there (collapse (transform &rules (let $v (superpose ((evalc (f) &program) (let $_ (add-atom &program (= (f) 2)) (empty))))) (done $v))))
!(own-equation-there (collapse (transform &rules (let $v (let $_ (add-atom &program (= (g) 3)) (evalc (g) &program))) (done $v))))
