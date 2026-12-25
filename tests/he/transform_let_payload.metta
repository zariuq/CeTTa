!(import! &self rhometta)

; A payload of the rho calculus is evaluated on views of its own.  A
; condition that runs one rests on what the payload read, as if it had read
; the space or the state itself.

(= (payload $code)
   (rhometta:run-canonical
      (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval $code))
               (rho:recv (rho:quote rho:nil) $x (rho:drop $x)))))
!(bind! &t (new-space))
!(bind! &jobs (new-space))
!(bind! &c (new-state 5))
!(add-atom &t (item 1))
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
(= (item) (payload (match &t (item $x) $x)))
(= (count) (payload (get-state &c)))
(= (how-many $list) (let $l $list (size-atom $l)))

; Nothing changes what was read: both jobs are done.
!(both (collapse (transform &jobs (, (let $v (item)) (take (job $j))) (done $v $j))))
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
!(both-states (collapse (transform &jobs (, (let $v (count)) (take (job $j))) (done $v $j))))

; Each path removes the item that both have read: one job is done.
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
!(one (how-many (collapse (transform &jobs (, (let $v (item)) (take (job $j)) (let $u (remove-atom &t (item 1)))) (done $v)))))
!(jobs-left (how-many (collapse (get-atoms &jobs))))

; Each path changes the state that both have read: one job is done.
!(add-atom &jobs (job 3))
!(one-state (how-many (collapse (transform &jobs (, (let $v (count)) (take (job $j)) (let $u (change-state! &c 6))) (done $v)))))
!(jobs-left (how-many (collapse (get-atoms &jobs))))
