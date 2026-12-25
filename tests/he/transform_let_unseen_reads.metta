; What a call reads inside a let is recorded, although the rule does not
; show it. An answer whose reads have changed is dropped, unless the same
; call gives it again. Conditions written as absent, unique or collect are
; checked by the reference in MeTTa as well.
!(import! &self (library lib_transform))
(= (sorted $s) (let $atoms (collapse (get-atoms $s)) (sort-atom $atoms)))
(= (stored $s) (let $atoms (collapse (get-atoms $s)) (size-atom $atoms)))

; Here the first firing withdraws the answers of the rest.
!(bind! &used (new-space))
!(bind! &free (new-space))
!(add-atom &free (job 1))
!(add-atom &free (job 2))
!(add-atom &free (job 3))
(= (unused) (let $all (collapse (match &used (used $u) $u)) (if (== $all ()) (match &free (job $y) $y) (empty))))
!(one-only (collapse (transform &free (, (let $x (unused)) (take (job $x))) (used $x) &used)))
!(left (stored &free) (stored &used))

; A call that writes is never asked twice. Its log has one line for each
; answer. Each answer rests on the one job that it has chosen.
!(bind! &logged (new-space))
!(bind! &log (new-space))
!(add-atom &logged (job 1))
!(add-atom &logged (job 2))
!(add-atom &logged (job 3))
(= (next-logged) (match &logged (job $y) (let $_ (add-atom &log (asked $y)) $y)))
!(writes-once (let $all (collapse (transform &logged (, (let $x (next-logged)) (take (job $x))) (done $x))) (size-atom $all)))
!(left (stored &logged) (sorted &log))

; Here an answer rests on all jobs, and only the first firing finds them all.
!(add-atom &logged (job 1))
!(add-atom &logged (job 2))
!(add-atom &logged (job 3))
(= (some-logged) (let $all (collapse (match &logged (job $y) $y)) (let $_ (add-atom &log (found $all)) (superpose $all))))
!(rests-on-all (collapse (transform &logged (, (let $x (some-logged)) (take (job $x))) (done $x))))
!(left (sorted &logged) (stored &log))
