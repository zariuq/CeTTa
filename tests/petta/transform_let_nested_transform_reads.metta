; A nested transform inside a premise rests on the atom each answer chose,
; until that path takes the atom itself, rather than on the whole space.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Each firing of a nested take consumes its own atom; taking later items must
; not invalidate earlier answers.
!(bind! &r1 (new-space))
!(bind! &s1 (new-space))
!(add-atoms &s1 ((item 1) (item 2) (item 3)))
!(nested-take-each (msort (collapse (transform &r1
  (let $v (transform &s1 (take (item $x)) $x))
  (done $v)))) (sorted &s1))

; A path that took (item 3) itself already consumed what it read; a later
; branch adding another (item 3) does not invalidate it.
!(bind! &s2 (new-space))
!(add-atom &s2 (item 3))
!(nested-once-take-then-add (collapse (transform &r1
  (let $v (superpose (
    (transform &s2 (once (take (item 3))) 1)
    (let $_ (add-atom &s2 (item 3)) (empty)))))
  (done $v))) (sorted &s2))

; A nested read chose (item 2); adding an unrelated (item 1) leaves it valid.
!(bind! &s3 (new-space))
!(add-atom &s3 (item 2))
!(nested-read-then-add (collapse (transform &r1
  (let $v (superpose (
    (transform &s3 (read (item $x)) $x)
    (let $_ (add-atom &s3 (item 1)) (empty)))))
  (done $v))) (sorted &s3))

; The inner let has only looked for its first result, and another result then
; replaces what it had read.  So it is evaluated again, and the outer match rests
; on what it reads then: what followed on its path stays, too.
(= (looks) (let $n (get-state seen) three))
(= (sees) (let $_ (change-state! seen 1) one))
!(change-state! seen 1)
!(bind! &s5 (new-space))
!(add-atom &s5 (item 3))
!(nested-let-again (collapse (transform &r1
  (let $v (transform &s5 (, (take (item $x)) (let $u (superpose ((looks) (sees))))) ($x $u)))
  (done $v))) (sorted &s5))
!(add-atom &s5 (item 3))
!(nested-let-again-and-one-more (collapse (transform &r1
  (let $v (transform &s5 (, (take (item $x)) (let $u (superpose ((looks) (sees)))) (let $w (looks))) ($x $u $w)))
  (done $v))) (sorted &s5))

; A nested once(take ...) on the rule's own space consumes one job; subsequent
; outer firings taking the remaining jobs must all succeed.
!(bind! &r4 (new-space))
!(add-atoms &r4 ((job 2) (job 2) (job 1)))
!(nested-take-own-space (msort (collapse (transform &r4
  (, (let $v (transform &r4 (once (take (job 2))) 1))
     (take (job $j)))
  (done $v $j)))) (sorted &r4))
