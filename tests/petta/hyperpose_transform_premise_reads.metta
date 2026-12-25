; Transform premise reads inside hyperpose and superpose: a firing makes a
; count or a lock it changed stale, choices of several branches let every job
; fire once, and a premise that writes elsewhere is asked once while each of
; its answers may fire.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))
(= (clear $s) (collapse (let $x (match $s $y $y) (remove-atom $s $x))))

!(bind! &counted (new-space))
!(add-atoms &counted ((tok 1) (tok 2) (tok 3)))
(= (how-many-par) (length (collapse (hyperpose ((match &counted (tok $y) $y)
                                                (match &counted (none $y) $y))))))
!(println! (stale-count-par
  (msort (collapse (transform &counted (, (let $k (how-many-par)) (take (tok $x))) (was $k))))
  (sorted &counted)))

!(bind! &lock (new-space))
!(add-atoms &lock ((want 1) (want 2) (want 3)))
(= (held-par) (length (collapse (hyperpose ((match &lock (holds $y) $y)
                                            (match &lock (holds $z) $z))))))
!(println! (one-holder-par
  (length (collapse (transform &lock (, (let 0 (held-par)) (take (want $x))) (holds $x) &lock)))
  (length (collapse (match &lock (holds $y) $y)))))

!(bind! &jobs (new-space))
!(add-atoms &jobs ((job 1) (job 2) (job 3) (task 4) (task 5)))
(= (next-par) (hyperpose ((match &jobs (job $y) $y) (match &jobs (task $y) $y))))
!(println! (every-job-par
  (msort (collapse (transform &jobs (, (let $x (next-par)) (take ($kind $x))) (done $x))))
  (sorted &jobs)))

!(add-atoms &jobs ((job 1) (job 2) (job 3) (task 4) (task 5)))
(= (next-turn) (superpose ((match &jobs (job $y) $y) (match &jobs (task $y) $y))))
!(println! (every-job-turn
  (msort (collapse (transform &jobs (, (let $x (next-turn)) (take ($kind $x))) (done $x))))
  (sorted &jobs)))

!(bind! &j (new-space))
(= (fill-j) (progn (add-atom &j (job 1)) (add-atom &j (job 2)) (add-atom &j (job 3))))
(= (p-match) (match &j (job $y) $y))
(= (p-hyperpose) (hyperpose ((match &j (job $y) $y))))
(= (p-if) (let $y (match &j (job $y) $y) (if (> $y 0) $y (empty))))
(= (p-case) (let $y (match &j (job $y) $y) (case $y ((1 1) (2 2) (3 3)))))
!(fill-j)
!(println! (pure-match (msort (collapse (transform &j (, (let $x (p-match)) (take (job $x))) (d $x)))) (sorted &j)))
!(clear &j) !(fill-j)
!(println! (pure-hyperpose (msort (collapse (transform &j (, (let $x (p-hyperpose)) (take (job $x))) (d $x)))) (sorted &j)))
!(clear &j) !(fill-j)
!(println! (pure-if (msort (collapse (transform &j (, (let $x (p-if)) (take (job $x))) (d $x)))) (sorted &j)))
!(clear &j) !(fill-j)
!(println! (pure-case (msort (collapse (transform &j (, (let $x (p-case)) (take (job $x))) (d $x)))) (sorted &j)))

!(bind! &log (new-space))
(= (first-writes) (hyperpose ((progn (add-atom &log (asked)) (match &j (job $y) $y)) (empty))))
(= (second-writes) (hyperpose ((empty) (progn (add-atom &log (asked)) (match &j (job $y) $y)))))
!(clear &j) !(clear &log) !(fill-j)
!(println! (first-writes-out
  (length (collapse (transform &j (, (let $x (first-writes)) (take (job $x))) (d $x))))
  (length (collapse (get-atoms &log)))))
!(clear &j) !(clear &log) !(fill-j)
!(println! (second-writes-out
  (length (collapse (transform &j (, (let $x (second-writes)) (take (job $x))) (d $x))))
  (length (collapse (get-atoms &log)))))
