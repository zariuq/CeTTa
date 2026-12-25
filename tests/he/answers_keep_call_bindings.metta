; What let binds holds for every answer of its body, whatever operation gives
; that answer: the variable has its value in the rest of the expression too.
; For each operation: the variable read outside, the operation where nothing is
; bound, and a body that fails after the binding, which leaves none behind.
(fact a)
(fact b)
(= (same $x) $x)
(= (none $x) (empty))
(= (both $x) $x)
(= (both $x) (box $x))
!(bind! &notes (new-space))
!(bind! &nothing (new-space))
!(add-atom &notes (note d))

; An operation of the program and one of the language.
!(collapse (pair $v (let $v c (same d))))
!(collapse (pair $v (let $v c (+ 1 2))))
!(collapse (pair (get-metatype $v) (same d)))
!(collapse (pair (case (let $v c (none d)) ((Empty no) ($r $r))) (get-metatype $v)))

; The first element of an expression, as it is or evaluated further.
!(collapse (pair $v (let $v c (car-atom (d e)))))
!(collapse (pair $v (let $v c (car-atom ((both d) e)))))
!(collapse (pair (get-metatype $v) (car-atom ((both d) e))))
!(collapse (pair (case (let $v c (car-atom ((none d) e))) ((Empty no) ($r $r))) (get-metatype $v)))

; The others.
!(collapse (pair $v (let $v c (cdr-atom (d e)))))
!(collapse (pair $v (let $v c (cdr-atom (d (box e))))))
!(collapse (pair (get-metatype $v) (cdr-atom (d e))))
!(collapse (pair (case (let $v c (cdr-atom (d (none e)))) ((Empty no) ($r $r))) (get-metatype $v)))

; collapse keeps the bindings of its operand to itself, not those around it.
!(collapse (pair $v (let $v c (collapse (both d)))))
!(collapse (pair $v (let $v c (collapse (none d)))))
!(collapse (pair $v (let $v c (collapse (let $w e $w)))))
!(collapse (pair (get-metatype $v) (collapse (both d))))
!(collapse (pair (let $v c (collapse (let $w e $w))) (get-metatype $w)))
!(collapse (pair (case (let $v c (let () (collapse (both d)) $v)) ((Empty no) ($r $r))) (get-metatype $v)))

; The solutions of match, one after the other, one inside the other, joined.
!(collapse (pair $v (let $v c (match &self (fact a) d))))
!(collapse (pair $v (let $v c (match &self (fact $x) $x))))
!(collapse (pair $v (let $v c (match &self (fact $x) (match &self (fact $x) (box $x))))))
!(collapse (pair $v (let $v c (match &self (, (fact $x) (fact $y)) (two $x $y)))))
!(collapse (pair $v (let $v c (match &notes (note $x) $x))))
!(collapse (pair (get-metatype $v) (match &self (fact a) d)))
!(collapse (pair (case (let $v c (match &self (fact c) d)) ((Empty no) ($r $r))) (get-metatype $v)))
!(collapse (pair (case (let $v c (match &self (fact $x) (none $x))) ((Empty no) ($r $r))) (get-metatype $v)))

; The atoms of a space.
!(collapse (pair $v (let $v c (get-atoms &notes))))
!(collapse (pair (get-metatype $v) (get-atoms &notes)))
!(collapse (pair (case (let $v c (get-atoms &nothing)) ((Empty no) ($r $r))) (get-metatype $v)))

; Writing to a space.
!(collapse (pair $v (let $v c (add-atom &notes (note e)))))
!(collapse (pair (get-metatype $v) (add-atom &notes (note f))))
!(collapse (pair (case (let $v c (let no (add-atom &notes (note g)) $v)) ((Empty no) ($r $r))) (get-metatype $v)))
!(collapse (pair $v (let $v c (add-atoms &notes ((note h) (note i))))))
!(collapse (pair (get-metatype $v) (add-atoms &notes ((note j)))))
!(collapse (pair (case (let $v c (let no (add-atoms &notes ((note k))) $v)) ((Empty no) ($r $r))) (get-metatype $v)))
!(collapse (pair $v (let $v c (remove-atom &notes (note d)))))
!(collapse (pair (get-metatype $v) (remove-atom &notes (note e))))
!(collapse (pair (case (let $v c (let no (remove-atom &notes (note f)) $v)) ((Empty no) ($r $r))) (get-metatype $v)))
!(let $all (collapse (get-atoms &notes)) (size-atom $all))

; A value in the last place of a form.
!(collapse (pair (same (let* (($w (box b))) $w)) $w))
!(collapse (pair (same (let* (($v a) ($w (two $v b))) $w)) (two $v $w)))
!(collapse (pair (same (let $w (same (box b)) (let* () $w))) $w))
!(collapse (pair (same (case a ((b no) ($v (box $v))))) $v))
!(collapse (pair (same (switch a ((b no) ($v (box $v))))) $v))
!(collapse (pair (same (unify a $v (box $v) no)) $v))
!(collapse (pair (get-metatype $w) (same (let* () (box b)))))
!(collapse (pair (case (same (let* (($w (box b)) (no $w)) $w)) ((Empty no) ($r $r))) (get-metatype $w)))

; The other forms that bind, before and after the operation.
!(collapse (pair $v (let* (($v c) ($w (car-atom ($v d)))) (cdr-atom ($w e)))))
!(collapse (pair (case c (($v (car-atom (d e))))) $v))
!(collapse (pair (switch c (($v (collapse (both d))))) $v))
!(collapse (pair (unify (two c a) (two $v $w) (match &self (fact $w) yes) no) (two $v $w)))
!(collapse (pair (match &self (fact $v) (car-atom (d e))) $v))

; The value agrees with what the rest binds, or there is no answer.
!(collapse (pair (let $v c (car-atom (d e))) (let $v c d)))
!(collapse (pair (let $v c (car-atom (d e))) (let $v e d)))
!(collapse (switch (let $v b (match &self (fact b) (both b))) (($v agrees))))
