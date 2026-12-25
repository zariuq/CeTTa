; A branch of hyperpose runs to its end before its first answer is taken.
; Who takes that answer alone, by once or a cut, has not made what the branch
; changed after it: a condition read before no longer holds.
!(import! &self (library lib_transform))
!(bind! &a (new-space))
!(bind! &b (new-space))
!(bind! &c (new-space))
!(bind! &d (new-space))
!(bind! &e (new-space))
!(bind! &f (new-space))
!(bind! &s (new-state 0))
(= (atoms-of $space) (length (collapse (get-atoms $space))))
(= (mark $space) (let $u (add-atom $space (seen)) late))
(= (two $space) (superpose (early (mark $space))))
(= (picked $space) (let $x (hyperpose ((two $space))) (let $u (cut) $x)))

; Not taken: the space changed on nobody's behalf.
!(collapse (transform &a (, (let $n (atoms-of &a)) (let $v (once (hyperpose ((two &a)))))) (once $n $v)))
!(collapse (get-atoms &a))
!(collapse (transform &b (, (let $n (atoms-of &b)) (let $v (picked &b))) (cut $n $v)))
!(collapse (transform &c (, (let $n (atoms-of &c)) (let $v (once (let $x (hyperpose ((two &c))) (let $y (get-state &s) ($x $y)))))) (once-later $n $v)))

; Taken: the first answer itself, or an alternative before it, made the change.
!(collapse (transform &d (, (let $n (atoms-of &d)) (let $v (once (hyperpose ((superpose ((mark &d) early))))))) (own $n $v)))
!(collapse (transform &e (, (let $n (atoms-of &e)) (let $v (once (hyperpose ((superpose ((let $u (mark &e) (empty)) early))))))) (before $n $v)))
; Every answer is asked for: the later one fires, whose way made the change.
!(collapse (transform &f (, (let $n (atoms-of &f)) (let $v (hyperpose ((two &f))))) (all $n $v)))
