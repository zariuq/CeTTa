; A let can have several answers, each found on a path of its own. An
; answer rests on what was read on its path. What another path wrote in
; between makes it stale. What its own path wrote does not.
!(import! &self (library lib_transform))
; A let that does something first (begin) is not evaluated again: what its
; results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))
!(bind! &rules (new-space))
!(bind! &box (new-space))
(= (set! $state $value) (let $_ (change-state! $state $value) $value))
(= (tick) (let $n (get-state clock) (set! clock (+ $n 1))))
(= (start $items) (let* (($_ (set! clock 0))
                         ($_ (collapse (match &box $item (remove-atom &box $item))))
                         ($_ (add-atoms &box $items))) ready))

; Every tick reads the time and replaces it. Three ticks are three answers.
!(start ())
!(three-ticks (collapse (transform &rules (let $v (superpose ((tick) (tick) (tick)))) (done $v))) (get-state clock))
!(start ())
!(ticks-used (collapse (transform &rules (let $v (let $t (superpose ((tick) (tick))) (+ $t 10))) (done $v))))
!(start ())
!(all-at-once (collapse (transform &rules (let $v (collapse (superpose ((tick) (tick))))) (done $v))))
!(start ())
!(first-only (collapse (transform &rules (let $v (once (superpose ((tick) (tick))))) (done $v))) (get-state clock))

; The time read before another path's tick is over. The time read after it is
; not, unless a third path ticks again.
!(start ())
!(read-then-tick (collapse (transform &rules (let $v (let $_ (begin) (superpose ((get-state clock) (tick))))) (done $v))))
!(start ())
!(tick-then-read (collapse (transform &rules (let $v (superpose ((tick) (get-state clock)))) (done $v))))
!(start ())
!(tick-read-tick (collapse (transform &rules (let $v (superpose ((tick) (get-state clock) (tick)))) (done $v))))

; Two paths share a reading. The one that replaced what was read stands.
!(start ())
!(first-writes (collapse (transform &rules (let $v (let $n (get-state clock) (superpose ((set! clock (+ $n 1)) $n)))) (done $v))))
!(start ())
!(second-writes (collapse (transform &rules (let $v (let* (($_ (begin)) ($n (get-state clock))) (superpose ($n (set! clock (+ $n 1)))))) (done $v))))
!(start ())
!(both-write (collapse (transform &rules (let $v (let $n (get-state clock) (superpose ((set! clock (+ $n 1)) (set! clock (+ $n 2)))))) (done $v))))

; A path that gave no answer wrote all the same.
!(start ())
!(write-and-fail (collapse (transform &rules (let $v (let* (($_ (begin)) ($n (get-state clock))) (superpose ($n (let $_1 (set! clock 5) (empty)))))) (done $v))))
!(start ())
!(failed-tick (collapse (transform &rules (let $v (superpose ((let $_ (tick) (empty)) (tick)))) (done $v))))

; What a path finds that it has written itself is no condition.
!(start ())
!(read-back (collapse (transform &rules (let $v (superpose ((let $_ (set! clock 5) (get-state clock)) (let $_ (set! clock 6) (get-state clock))))) (done $v))))

; A path that goes on from one atom of a match rests on that atom.
!(start ((item 1) (item 2) (item 3)))
!(take-each (collapse (transform &rules (let $v (match &box (item $x) (let $_ (remove-atom &box (item $x)) $x))) (done $v))) (collapse (get-atoms &box)))
!(start ((item 1) (item 2) (item 3)))
!(take-the-last (collapse (transform &rules (let $v (match &box (item $x) (let $_ (remove-atom &box (item 3)) $x))) (done $v))))
!(start ((item 1) (item 1)))
!(equal-items (collapse (transform &rules (let $v (match &box (item $x) (let $_ (remove-atom &box (item $x)) $x))) (done $v))))
!(start ((item 1) (item 1)))
!(both-items (collapse (transform &rules (let $v (match &box (item $x) (let* (($_ (remove-atom &box (item $x))) ($_ (remove-atom &box (item $x)))) $x))) (done $v))))

; What gathers the atoms of a match rests on all of them.
!(start ((item 1) (item 2) (item 3)))
!(gathered (collapse (transform &rules (let $v (let $all (collapse (match &box (item $x) $x)) (superpose ((let $_ (remove-atom &box (item 1)) (length $all)) (length $all))))) (done $v))))

; The second pattern is matched in the box as it was when the match began.
!(start ((left 1) (left 2) (right 1) (right 2)))
!(pairs (collapse (transform &rules (let $v (match &box (, (left $x) (right $y)) (let $_ (remove-atom &box (right $y)) ($x $y)))) (done $v))) (collapse (get-atoms &box)))
