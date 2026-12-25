; A stored prefix with two read/take clauses on the same atom requires enough
; copies before entering its let premises. What a premise adds cannot create a
; candidate that did not exist when the call began, and depleted candidates must
; not run premise side effects.
!(import! &self (library lib_transform))
(= (tick $c) (let $n (get-state $c) (let $_ (change-state! $c (+ $n 1)) (+ $n 1))))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Only one (job 1) exists: two takes must not enter let and fire on a copy
; added by the premise itself.
!(bind! &r1 (new-space))
!(add-atom &r1 (job 1))
!(two-takes-self-add (collapse (transform &r1
  (, (take (job 1)) (take (job 1)) (let $_ (add-atom &r1 (job 1))))
  (done))) (sorted &r1))

; Same for a read plus a take of the same atom when only one copy exists.
!(bind! &r2 (new-space))
!(add-atom &r2 (job 1))
!(read-take-self-add (collapse (transform &r2
  (, (read (job 1)) (take (job 1)) (let $_ (add-atom &r2 (job 1))))
  (done))) (sorted &r2))

; Candidate ($x = 2) needs two copies of (job 2) and must not tick the counter
; before valid candidate ($x = 1) runs.
!(bind! &r3 (new-space))
!(add-atoms &r3 ((job 2) (job 1)))
!(change-state! c3 0)
!(read-take-tick (collapse (transform &r3
  (, (read (job $x)) (take (job 2)) (let $n (tick c3)))
  ($x $n))) (get-state c3) (sorted &r3))

; After the first firing takes two of three copies, only one copy remains:
; later prefix candidates must not enter let and tick again.
!(bind! &r4 (new-space))
!(add-atoms &r4 ((job 1) (job 1) (job 1)))
!(change-state! c4 0)
!(three-copies-two-takes (collapse (transform &r4
  (, (take (job 1)) (take (job 1)) (let $n (tick c4)))
  (done $n))) (get-state c4) (sorted &r4))
