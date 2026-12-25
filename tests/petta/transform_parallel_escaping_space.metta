; Escaping (new-space) values returned from hyperpose branches retain their
; read observations after transfer to the parent, including when a branch
; reads a space and then empties it back to revision 0 before transfer.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))
(= (clear $s) (collapse (let $x (match $s $y $y) (remove-atom $s $x))))
(= (spin $n) (if (<= $n 0) ok (spin (- $n 1))))

; Populated escaping space: Firing 1 removes (k 1) from the transferred space;
; Firing 2 must see the mutation and be refused.
!(bind! &jobs (new-space))
!(add-atoms &jobs ((job 1) (job 2)))
(= (mk-seq) (superpose ((let $tmp (new-space) (progn (add-atom $tmp (k 1)) (let $v (match $tmp (k $x) $x) (pair $tmp $v)))) (empty))))
!(b2-seq-out (msort (collapse (transform &jobs (, (let (pair $sp $v) (mk-seq)) (take (job $j)))
  (progn (remove-atom $sp (k 1)) (done $v $j (collapse (match $sp (k $y) $y))))))) (sorted &jobs))

!(clear &jobs)
!(add-atoms &jobs ((job 1) (job 2)))
(= (mk-par) (hyperpose ((let $tmp (new-space) (progn (add-atom $tmp (k 1)) (let $v (match $tmp (k $x) $x) (pair $tmp $v)))) (empty))))
!(b2-par-out (msort (collapse (transform &jobs (, (let (pair $sp $v) (mk-par)) (take (job $j)))
  (progn (remove-atom $sp (k 1)) (done $v $j (collapse (match $sp (k $y) $y))))))) (sorted &jobs))

!(clear &jobs)
!(add-atoms &jobs ((job 1) (job 2)))
(= (mk-once-par)
  (once (hyperpose (
    (let $tmp (new-space) (progn (add-atom $tmp (k 1)) (let $v (match $tmp (k $x) $x) (pair $tmp $v))))
    (progn (spin 10000) (empty))))))
!(b2-once-out (msort (collapse (transform &jobs (, (let (pair $sp $v) (mk-once-par)) (take (job $j)))
  (progn (remove-atom $sp (k 1)) (done $v $j (collapse (match $sp (k $y) $y))))))) (sorted &jobs))

; Escaping space populated, read, then emptied back to revision 0 in a later
; alternative before transfer: the read is stale, so Firing 1 must be refused
; identically under sequential superpose, 1 worker, and 4 workers.
!(clear &jobs)
!(add-atoms &jobs ((job 1) (job 2)))
(= (mk-emptied-seq)
  (let $tmp (new-space)
    (progn (add-atom $tmp (k 1))
      (superpose (
        (let $v (match $tmp (k $x) $x) (pair $tmp $v))
        (progn (remove-atom $tmp (k 1)) (empty)))))))
!(b2-emptied-seq-out (msort (collapse (transform &jobs (, (let (pair $sp $v) (mk-emptied-seq)) (take (job $j)))
  (done $v $j (collapse (match $sp (k $y) $y)))))) (sorted &jobs))

!(clear &jobs)
!(add-atoms &jobs ((job 1) (job 2)))
(= (mk-emptied-par)
  (hyperpose (
    (let $tmp (new-space)
      (progn (add-atom $tmp (k 1))
        (superpose (
          (let $v (match $tmp (k $x) $x) (pair $tmp $v))
          (progn (remove-atom $tmp (k 1)) (empty))))))
    (empty))))
!(b2-emptied-par-out (msort (collapse (transform &jobs (, (let (pair $sp $v) (mk-emptied-par)) (take (job $j)))
  (done $v $j (collapse (match $sp (k $y) $y)))))) (sorted &jobs))
