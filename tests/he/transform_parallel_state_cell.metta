; HE StateCell read tracking under Transform and hyperpose (--lang he --profile extended):
; 1. Read-only hyperpose branch: Firing 1 mutates the cell; Firing 2 is refused.
; 2. Cross-branch write in hyperpose: Branch 0 reads 10 while Branch 1 writes 77;
;    no firing may observe stale 10.
; 3. One branch reads the cell and replaces its value (10 -> 20), in superpose
;    and in hyperpose. Its answer asks nothing more of the cell: the first
;    firing writes 99, and the second job shares the answer.
!(import! &self (library lib_transform))

; 1. Control: read-only hyperpose
!(bind! &st1 (new-state 10))
!(bind! &jobs1 (new-space))
!(add-atom &jobs1 (job 1))
!(add-atom &jobs1 (job 2))
(= (he-read-only) (hyperpose ((get-state &st1) (empty))))
!(state-control (collapse (transform &jobs1 (, (let $v (he-read-only)) (take (job $j)))
  (let $_ (change-state! &st1 99) (done $v $j (get-state &st1))))))

; 2. Cross-branch write in hyperpose: Branch 0 reads 10, Branch 1 writes 77.
!(bind! &st2 (new-state 10))
!(bind! &jobs2 (new-space))
!(add-atom &jobs2 (job 1))
!(add-atom &jobs2 (job 2))
(= (he-cross-branch) (hyperpose ((get-state &st2) (let $_ (change-state! &st2 77) (empty)))))
!(state-cross-branch (collapse (transform &jobs2 (, (let $v (he-cross-branch)) (take (job $j)))
  (let $_ (change-state! &st2 99) (done $v $j (get-state &st2))))))

; 3a. Single-branch read+write in superpose, then RHS writes 99.
!(bind! &st3a (new-state 10))
!(bind! &jobs3a (new-space))
!(add-atom &jobs3a (job 1))
!(add-atom &jobs3a (job 2))
(= (he-rw-seq) (superpose ((let $v (get-state &st3a) (let $_ (change-state! &st3a 20) $v)) (empty))))
!(state-rw-seq (collapse (transform &jobs3a (, (let $v (he-rw-seq)) (take (job $j)))
  (let $_ (change-state! &st3a 99) (done $v $j (get-state &st3a))))))

; 3b. Single-branch read+write in hyperpose, then RHS writes 99.
!(bind! &st3b (new-state 10))
!(bind! &jobs3b (new-space))
!(add-atom &jobs3b (job 1))
!(add-atom &jobs3b (job 2))
(= (he-rw-par) (hyperpose ((let $v (get-state &st3b) (let $_ (change-state! &st3b 20) $v)) (empty))))
!(state-rw-par (collapse (transform &jobs3b (, (let $v (he-rw-par)) (take (job $j)))
  (let $_ (change-state! &st3b 99) (done $v $j (get-state &st3b))))))
