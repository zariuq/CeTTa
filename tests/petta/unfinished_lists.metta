; A list is a chain of cells (cons HEAD TAIL), and a chain may end in an
; unbound variable or in an atom that is no list.  An operation that needs
; the whole list has no answer at such an end or raises an error, one that
; finds what it looks for before the end answers, and one that can finish
; the list binds its end.  Each operation is asked of a finished list first.
(= (ask reverse $l) (reverse $l))
(= (ask last $l) (last $l))
(= (ask append $l) (append $l (9)))
(= (ask onto $l) (append (9) $l))
(= (ask length $l) (length $l))
(= (ask sort $l) (sort $l))
(= (ask unique $l) (unique-atom $l))
(= (ask exclude $l) (exclude-item 1 $l))
(= (ask common $l) (intersection-atom $l (1 9)))
(= (ask without $l) (subtraction-atom $l (1 9)))
(= (ask least $l) (min-atom $l))
(= (ask greatest $l) (max-atom $l))
(= (ask map $l) (map-atom $l $x (got $x)))
(= (ask fold $l) (foldl-atom $l 0 $a $x (+ $a $x)))
(= (ask each $l) (superpose $l))
(= (ask first $l) (index-atom $l 0))
(= (ask second $l) (index-atom $l 1))
(= (ask member $l) (is-member 1 $l))
(= (ask alpha $l) (is-alpha-member 1 $l))
(= (ask absent $l) (is-alpha-member 5 $l))
(= (ask tail $l) (cdr-atom $l))
(= (all $op $l) (case (catch (collapse (ask $op $l))) (((Error $what $where) raises) ($answers $answers))))
(= (one $op $l) (collapse (once (ask $op $l))))
(= (operations) (cdr-atom (names reverse last append onto length sort unique exclude common without least
                                 greatest map fold each first second member alpha absent tail)))

; A finished list, however it was built.
!(map-atom (operations) $op (of $op (all $op (cons 1 (cons 5 ())))))
; A list that ends in a number, and one that ends in a function waiting for an argument.
!(map-atom (operations) $op (of $op (all $op (cons 1 5))))
!(map-atom (operations) $op (of $op (all $op (cons 1 (max 1)))))
; The same asked directly.
!(reverse (cons 1 5))
!(append (cons 1 5) (2))
!(append (1) (max 1))
!(let $l (cons 1 5) (superpose $l))
!(let $l (cons 1 5) (let $c (collapse (superpose $l)) (length $c)))
!(is-alpha-member 1 (cons 2 (cons 1 a)))
!(is-alpha-member 5 (cons 1 5))
; The greatest and the least of a list that ends in an atom: which error, and that an
; element is read as a number only where it is compared with another one.
(= (what $answer) (case $answer (((Error $what $where) $what) ($value $value))))
!(what (catch (max-atom (cons 1 5))))
!(what (catch (min-atom (cons 1 5))))
!(what (catch (max-atom (cons a 5))))
!(what (catch (min-atom (cons True 5))))
!(what (catch (max-atom (cons 1 (cons a 5)))))
!(what (catch (min-atom (cons a (cons 1 5)))))
!(what (catch (max-atom (cons a ()))))
!(what (catch (min-atom (cons a (cons 1 ())))))
!(max-atom (cons 2 (cons 1 ())))
; A list whose end is not known yet: the first answer.
!(let $r (one reverse (cons 1 $o)) (got $r $o))
!(once (last (cons 1 $o)))
!(all unique (cons 1 $o))
!(once (let $r (append (cons 1 $o) (2)) (got $r $o)))
!(once (let $l (cons 1 $o) (superpose $l)))
!(let $r (is-alpha-member 7 (cons 1 $o)) (got $r $o))
; Whether two lists can be made equal, with an end that is not known yet.
!(=? (cons 1 $o) (1 2))
!(=? (cons 1 $o) (2 2))
!(=? (cons 1 $o) ())
!(=? (cons 1 5) (cons 1 $p))
!(=? (cons 1 5) (1 5))
!(=? (cons $o $o) ((1 2) 1 2))
!(=? (cons $o $o) ((1 2) 1 3))
; A list that ends in an atom has a hash of its own, and one with an unknown end none.
!(== (term_hash (cons 1 5)) (term_hash (cons 1 5)))
!(== (term_hash (cons 1 5)) (term_hash (1 5)))
!(term_hash (a (cons 1 5)))
!(term_hash (cons 1 (max 1)))
!(is-var (term_hash (cons 1 $o)))
!(is-var (term_hash (cons 1 5)))
