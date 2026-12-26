; A list whose only use is to be counted has the length it has when it is
; read: a call that it holds is data, and is not evaluated for the count.
(= (three $n) (a b c))
(= (up $n) (if (== $n 0) () (cons-atom $n (up (- $n 1)))))
!(let $list (cons-atom k (three 1)) (size-atom $list))
!(let $list (cons-atom k (three 1)) $list)
!(let $list (cons-atom three (1)) (size-atom $list))
!(let $list (cons-atom three (1)) (let $longer (cons-atom k $list) (size-atom $longer)))
!(let $list (cons-atom three (1)) (let $rest (cdr-atom $list) (size-atom $rest)))
!(let $rest (cdr-atom (j three 1)) (size-atom $rest))
!(let $rest (cdr-atom (three 1)) (size-atom $rest))
!(let $rest (cdr-atom (three 1)) $rest)
; A call that a let evaluates is counted by its answer.
!(let $made (three 1) (size-atom $made))
!(let $made (three 1) (let $longer (cons-atom k $made) (size-atom $longer)))
; `cons-atom` takes its operands unevaluated: the list is (5 up (- 5 1)).
!(let $list (up 5) (size-atom $list))
!(let $list (up 5) $list)
!(size-atom (up 5))
