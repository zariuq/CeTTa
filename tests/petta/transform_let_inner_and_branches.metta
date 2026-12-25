!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))

; An inner transform chooses freely among its matches.  An alternative that
; is tried because no match was left rests on all of them.  It rests on them
; as they were read, and what the path itself did later is no change.

!(bind! &items (new-space))
!(bind! &jobs (new-space))
(= (start) (let* (($a (collapse (match &items $x (remove-atom &items $x)))) ($b (collapse (match &jobs $x (remove-atom &jobs $x))))
                  ($c (add-atoms &items ((item 2) (item 1)))) ($d (add-atoms &jobs ((job 1) (job 3))))) ready))
(= (waiting) (length (collapse (get-atoms &jobs))))
(= (inner) (transform &items (, (take (item $x)) (let $n (waiting))) (+ $x $n)))

; No answer of the inner transform is 99, so the cut is not reached and the
; second alternative answers 2.  The rule has taken job 3 before and takes
; job 1 after it.
!(start)
!(cut-not-reached (collapse (transform &jobs (, (take (job 3)) (let $v (superpose ((let $y (inner) (if (== $y 99) (let $u (cut) $y) (empty))) 2))) (take (job $j))) (done $v $j))))
!(start)
!(without-cut (collapse (transform &jobs (, (take (job 3)) (let $v (superpose ((let $y (inner) (empty)) 2))) (take (job $j))) (done $v $j))))
; Here a later alternative takes the job that the inner transform had
; counted, so the answer 2 is not used.
!(start)
!(changed-later (collapse (transform &jobs (, (let $v (superpose ((let $y (inner) (if (== $y 99) (let $u (cut) $y) (empty))) 2 (let $u (remove-atom &jobs (job 1)) (empty)))))) $v)))

; A function that is memoized or tabled keeps the answer it has given.  The
; branches of a condition share it, whatever else they contain.

!(bind! &go (new-space))
!(add-atom &go (go))
!(bind! &box (new-space))
!(add-atom &box (item 1))
(= (kept $x) (+ $x (length (collapse (match &box (item $y) $y)))))
(= (held $x) (+ $x (length (collapse (match &box (item $y) $y)))))
!(memoize kept)
!(tabled (held $x))
!(asked-first (kept 10) (held 10))
!(add-atom &box (item 2))
!(in-session (kept 10) (held 10) (kept 20) (held 20))
!(in-branches (collapse (transform &go (, (let $v (hyperpose ((kept 10) (held 10))))) $v)))
!(beside-a-let (collapse (transform &go (, (let $v (superpose ((hyperpose ((superpose ((kept 10) (let $x 1 (empty)))) (superpose ((held 10) (let* (($x 1)) (empty)))))) 0)))) $v)))
!(first-asked-in-a-branch (collapse (transform &go (, (let $v (hyperpose ((superpose ((kept 30) (let $x 1 (empty)))) (held 30))))) $v)))
!(add-atom &box (item 3))
!(kept-from-there (kept 30) (held 30))
!(asked-later (kept 40) (held 40))
