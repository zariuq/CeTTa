; A let asks once for each candidate. A firing can change what the other
; candidates have read. Each of them fires if its call still gives the
; same answer, and no other answer takes its place.
!(import! &self (library lib_transform))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; Taking one job leaves the answers for the other jobs as they were.
!(bind! &jobs (new-space))
!(add-atoms &jobs ((job 1) (job 2) (job 3)))
(= (next) (match &jobs (job $y) $y))
!(every-job (msort (collapse (transform &jobs (, (let $x (next)) (take (job $x))) (done $x)))) (sorted &jobs))

; The same with the results in the space that the call reads.
!(add-atoms &jobs ((job 1) (job 2) (job 3)))
!(published (collapse (transform &jobs (, (let $x (next)) (take (job $x))) (done $x) &jobs)) (sorted &jobs))

; The call reads another space, which the firings change as well.
!(bind! &work (new-space))
!(bind! &allowed (new-space))
!(add-atoms &work ((job 1) (job 2) (job 3)))
!(add-atoms &allowed ((ok 1) (ok 3)))
(= (allowed) (match &allowed (ok $y) $y))
!(other-space (msort (collapse (transform &work (, (let $x (allowed)) (take (job $x)) (take &allowed (ok $x))) (done $x))))
   (sorted &work) (sorted &allowed))

; The other answers count the jobs that are left, so they change.
!(bind! &counted (new-space))
!(add-atoms &counted ((tok 1) (tok 2) (tok 3)))
(= (how-many) (length (collapse (match &counted (tok $y) $y))))
!(changed (msort (collapse (transform &counted (, (take (tok $x)) (let $k (how-many))) (was $k)))) (sorted &counted))

; An argument is a value. It stays data when the call is asked again.
!(bind! &terms (new-space))
!(add-atoms &terms (((sum 1 2)) ((sum 3 4))))
(= (sum $a $b) (+ $a $b))
(= (known $t) (match &terms ($t) (seen $t)))
!(as-data (msort (collapse (transform &terms (, (take ($t)) (let $k (known $t))) (found $k)))) (sorted &terms))

; Two equal answers are two candidates. One job is enough for one of them.
!(bind! &pair (new-space))
!(add-atoms &pair ((job 1) (mark) (mark)))
(= (marked) (match &pair (mark) yes))
!(equal-answers (collapse (transform &pair (, (let $x (marked)) (take (job $j))) (done $x $j))) (sorted &pair))
