; A collection that is only counted need not be built, as long as nothing else can
; see it.  Where an expression is kept as written, in a stored atom, a pattern, a
; quotation or a parameter declared Atom, the collection itself belongs there.
!(bind! &q (new-space))
!(bind! &out (new-space))
!(add-atom &q (task 1))
!(add-atom &q (task 2))
!(add-atom &q (n (size-atom (1 2))))
(= (tasks) (collapse (match &q (task $t) $t)))
(: keep (-> Atom Atom))
(= (keep $x) (quote $x))

!(let $ts (tasks) (quote (size-atom $ts)))
!(let $ts (tasks) (keep (size-atom $ts)))
!(let $ts (tasks) (add-atom &out (direct (size-atom $ts))))
!(let* (($ts (tasks)) ($k direct)) (add-atom &out (sequential (size-atom $ts))))
!(collapse (match &out (direct $x) (quote $x)))
!(collapse (match &out (sequential $x) (quote $x)))
!(let $ts (tasks) (match &q (n (size-atom $ts)) found))
!(let $ts (tasks) (case (quote (size-atom (1 2))) (((quote (size-atom $ts)) quoted) ((size-atom $ts) plain) ($other missed))))
!(let $ts (tasks) (remove-atom &q (n (size-atom $ts))))
!(collapse (match &q (n $x) left))
; Where it runs, it is counted.
!(let $ts (tasks) (size-atom $ts))
!(let $ts (tasks) (if (== (size-atom $ts) 2) two other))
!(let $ts (tasks) (pair (size-atom $ts) (size-atom $ts)))
; A match with several patterns has as many answers as its patterns give together.
; HE reads (| A B) as a choice of patterns; in PeTTa it is one pattern like any other.
!(add-atom &q (job 2))
!(add-atom &q (job 3))
!(let $ts (collapse (match &q (| (task $t) (job $t)) $t)) (size-atom $ts))
!(let $ts (collapse (match &q (, (task $t) (job $t)) $t)) (size-atom $ts))
!(let $ts (collapse (match &q (, (| (task $t) (job $t)) (job $t)) $t)) (size-atom $ts))
!(let $ts (collapse (match &q (, (task $t)) $t)) (size-atom $ts))
!(let $ts (collapse (match &q (,) one)) (size-atom $ts))
