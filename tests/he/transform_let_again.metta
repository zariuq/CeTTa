; A let asks once for each candidate. A firing can change what the other
; candidates have read. Each of them fires if its call still gives the
; same answer, and no other answer takes its place.
!(import! &self (library lib_transform))
(= (sorted $s) (let $atoms (collapse (get-atoms $s)) (sort-atom $atoms)))

; Taking one job leaves the answers for the other jobs as they were.
!(bind! &jobs (new-space))
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
!(add-atom &jobs (job 3))
(= (next) (match &jobs (job $y) $y))
!(every-job (collapse (transform &jobs (, (let $x (next)) (take (job $x))) (done $x))))
!(left (sorted &jobs))

; The same with the results in the space that the call reads.
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
!(add-atom &jobs (job 3))
!(published (collapse (transform &jobs (, (let $x (next)) (take (job $x))) (done $x) &jobs)))
!(left (sorted &jobs))

; The call reads another space, which the firings change as well.
!(bind! &work (new-space))
!(bind! &allowed (new-space))
!(add-atom &work (job 1))
!(add-atom &work (job 2))
!(add-atom &work (job 3))
!(add-atom &allowed (ok 1))
!(add-atom &allowed (ok 3))
(= (allowed) (match &allowed (ok $y) $y))
!(other-space (collapse (transform &work (, (let $x (allowed)) (take (job $x)) (take &allowed (ok $x))) (done $x))))
!(left (sorted &work) (sorted &allowed))

; The other answers count the jobs that are left, so they change.
!(bind! &counted (new-space))
!(add-atom &counted (tok 1))
!(add-atom &counted (tok 2))
!(add-atom &counted (tok 3))
(= (how-many) (let $all (collapse (match &counted (tok $y) $y)) (size-atom $all)))
!(changed (collapse (transform &counted (, (take (tok $x)) (let $k (how-many))) (was $k))))
!(left (sorted &counted))

; An argument is a value. It stays data when the call is asked again.
!(bind! &terms (new-space))
!(add-atom &terms ((sum 1 2)))
!(add-atom &terms ((sum 3 4)))
(= (sum $a $b) (+ $a $b))
(: known (-> Atom %Undefined%))
(= (known $t) (match &terms ($t) (quote (seen $t))))
!(as-data (collapse (transform &terms (, (take ($t)) (let $k (known $t))) (found $k))))
!(left (sorted &terms))

; Two equal answers are two candidates. One job is enough for one of them.
!(bind! &pair (new-space))
!(add-atom &pair (job 1))
!(add-atom &pair (mark))
!(add-atom &pair (mark))
(= (marked) (match &pair (mark) yes))
!(equal-answers (collapse (transform &pair (, (let $x (marked)) (take (job $j))) (done $x $j))))
!(left (sorted &pair))
