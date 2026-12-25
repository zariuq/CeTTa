; PeTTa named state under Transform and hyperpose:
; 1. Worker-local named state inside cooperative hyperpose must not leak a
;    transient registry into the parent Transform scope and refuse valid firings.
; 2. A premise that read a shared named state and replaced its value asks
;    nothing more of it: both jobs share the answer, whatever the first firing
;    writes. A premise that only read it does: the first firing's write leaves
;    the second job where it is.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Worker-local named state: both jobs must fire under 1 worker and 4 workers.
!(bind! &jobs_local (new-space))
!(add-atoms &jobs_local ((job 1) (job 2)))
(= (local-named-par) (hyperpose ((progn (change-state! localst 7) (get-state localst)) (empty))))
!(local-named-out (msort (collapse (transform &jobs_local (, (let $v (local-named-par)) (take (job $j))) (seen $v $j)))) (sorted &jobs_local))

; Shared named state read-modify-write in premise, then mutated by Firing 1 RHS.
!(change-state! shared_rmw 10)
!(bind! &jobs_rmw (new-space))
!(add-atoms &jobs_rmw ((job 1) (job 2)))
(= (shared-named-rmw) (let $v (get-state shared_rmw) (progn (change-state! shared_rmw 20) $v)))
!(shared-rmw-out (msort (collapse (transform &jobs_rmw (, (let $v (shared-named-rmw)) (take (job $j)))
  (progn (change-state! shared_rmw 99) (done $v $j (get-state shared_rmw)))))) (sorted &jobs_rmw))

; Shared named state only read in the premise, then changed by Firing 1 RHS.
!(change-state! shared_read 10)
!(bind! &jobs_read (new-space))
!(add-atoms &jobs_read ((job 1) (job 2)))
(= (shared-named-read) (superpose ((get-state shared_read) (empty))))
!(shared-read-out (msort (collapse (transform &jobs_read (, (let $v (shared-named-read)) (take (job $j)))
  (progn (change-state! shared_read 99) (done $v $j (get-state shared_read)))))) (sorted &jobs_read))
