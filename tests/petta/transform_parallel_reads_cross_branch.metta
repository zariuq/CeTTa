; Parallel and cooperative hyperpose read tracking under Transform: what
; another branch, the loser of a once or an earlier firing changed, a first
; write to an empty location included, never lets a rule fire on a stale
; premise, with one worker as with four. What a branch removed itself, in a
; transaction or not, is no condition of its answer.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))
(= (clear $s) (collapse (let $x (match $s $y $y) (remove-atom $s $x))))
(= (spin $n) (if (<= $n 0) ok (spin (- $n 1))))

; Two-branch read + delete race on a shared space.
!(bind! &s1 (new-space))
!(add-atoms &s1 ((a 1) (tok 1) (tok 2) (tok 3)))
(= (r1-seq) (superpose ((match &s1 (a $x) $x) (progn (remove-atom &s1 (a 1)) (empty)))))
!(r1-seq-out (msort (collapse (transform &s1 (, (let $v (r1-seq)) (take (tok $t))) (seen $v $t (collapse (match &s1 (a $y) $y)))))) (sorted &s1))

!(clear &s1)
!(add-atoms &s1 ((a 1) (tok 1) (tok 2) (tok 3)))
(= (r1-par) (hyperpose ((match &s1 (a $x) $x) (progn (spin 1500) (remove-atom &s1 (a 1)) (empty)))))
!(r1-par-out (msort (collapse (transform &s1 (, (let $v (r1-par)) (take (tok $t))) (seen $v $t (collapse (match &s1 (a $y) $y)))))) (sorted &s1))

; once(hyperpose(winner, loser)): a loser deleting the read fact must never
; allow a firing after (a 1) is gone.
!(bind! &s2 (new-space))
!(add-atoms &s2 ((a 1) (tok 1) (tok 2) (tok 3)))
(= (r1-once-par)
  (once (hyperpose (
    (let $v (match &s2 (a $x) $x) (progn (spin 3000) (val $v)))
    (progn (spin 500) (remove-atom &s2 (a 1)) (spin 10000) (empty))))))
(= (no-stale-seen $rows)
  (if (== $rows ()) true
    (let ($row $rest) (decons-atom $rows)
      (case $row
        (((seen $v $t ()) false)
         ($_ (no-stale-seen $rest)))))))
!(r1-once-valid
  (no-stale-seen
    (collapse (transform &s2 (, (let (val $v) (r1-once-par)) (take (tok $t)))
      (seen $v $t (collapse (match &s2 (a $y) $y)))))))

; Two-branch race on an unmaterialized logical space location.
!(bind! &jobs1c (new-space))
!(add-atoms &jobs1c ((job 1) (job 2)))
(= (r1c-seq) (superpose ((length (collapse (match &loc1c_seq (a $x) $x))) (progn (add-atom &loc1c_seq (a 1)) (empty)))))
!(r1c-seq-out (msort (collapse (transform &jobs1c (, (let $k (r1c-seq)) (take (job $j))) (seen $k $j (length (collapse (match &loc1c_seq (a $y) $y))))))) (sorted &jobs1c))

!(clear &jobs1c)
!(add-atoms &jobs1c ((job 1) (job 2)))
(= (r1c-par) (hyperpose ((length (collapse (match &loc1c_par (a $x) $x))) (progn (spin 1500) (add-atom &loc1c_par (a 1)) (empty)))))
!(r1c-par-out (msort (collapse (transform &jobs1c (, (let $k (r1c-par)) (take (job $j))) (seen $k $j (length (collapse (match &loc1c_par (a $y) $y))))))) (sorted &jobs1c))

; One branch reads an atom and removes it, also inside a transaction. Its
; answer asks nothing more of that atom, and every job shares the answer.
!(bind! &s1d (new-space))
!(add-atoms &s1d ((a 1) (tok 1) (tok 2) (tok 3)))
(= (r1d-seq) (superpose ((let $v (match &s1d (a $x) $x) (progn (remove-atom &s1d (a 1)) $v)) (empty))))
!(r1d-seq-out (msort (collapse (transform &s1d (, (let $v (r1d-seq)) (take (tok $t))) (seen $v $t (collapse (match &s1d (a $y) $y)))))) (sorted &s1d))

!(clear &s1d)
!(add-atoms &s1d ((a 1) (tok 1) (tok 2) (tok 3)))
(= (r1d-par) (hyperpose ((let $v (match &s1d (a $x) $x) (progn (remove-atom &s1d (a 1)) $v)) (empty))))
!(r1d-par-out (msort (collapse (transform &s1d (, (let $v (r1d-par)) (take (tok $t))) (seen $v $t (collapse (match &s1d (a $y) $y)))))) (sorted &s1d))

!(clear &s1d)
!(add-atoms &s1d ((a 1) (tok 1) (tok 2)))
(= (r1d-tx-par) (hyperpose ((transaction (let $v (match &s1d (a $x) $x) (progn (remove-atom &s1d (a 1)) $v))) (empty))))
!(r1d-tx-out (msort (collapse (transform &s1d (, (let $v (r1d-tx-par)) (take (tok $t))) (seen $v $t (collapse (match &s1d (a $y) $y)))))) (sorted &s1d))

; One branch only reads the atom, and the first firing removes it: no other
; job can use the answer.
!(clear &s1d)
!(add-atoms &s1d ((a 1) (tok 1) (tok 2)))
(= (r1e-par) (hyperpose ((match &s1d (a $x) $x) (empty))))
!(r1e-out (msort (collapse (transform &s1d (, (let $v (r1e-par)) (take (tok $t)))
  (let $_ (remove-atom &s1d (a 1)) (seen $v $t (collapse (match &s1d (a $y) $y))))))) (sorted &s1d))
