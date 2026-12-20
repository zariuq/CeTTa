!(import! &self (library lib_transform))
(= (show $s) (sort-atom (collapse (match $s $a $a))))
(= (pack $items) (cons-atom tuple $items))

; A stored atom may hold a variable.  What a rule makes from the atom keeps that
; variable where the atom had it: the made atom (st2 (1 $x) (k $x)) holds one
; variable twice, so a later rule that meets (k 5) finds 5 in the other place.
!(bind! &plain (new-space))
!(add-atom &plain (st (1 $x) (k $x)))
!(plain-count (collapse (transform &plain (take (st $acc $k)) (st2 $acc $k) &plain)))
!(plain-made (show &plain))
!(plain-bound (collapse (transform &plain (take (st2 ($one $a) (k 5))) (bound $a))))

; The same when the rule computes a value from the atom in a let conjunct: the
; value's variable is the atom's, not a copy of it.
!(bind! &computed (new-space))
!(add-atom &computed (st (1 $y) (k $y)))
!(computed-count (collapse (transform &computed (, (take (st $acc $k)) (let $v (pack $acc)))
                             (st2 $v $k) &computed)))
!(computed-made (show &computed))
!(computed-bound (collapse (transform &computed (take (st2 (tuple $one $a) (k 5))) (bound $a))))

; Negative: two atoms that each hold a variable of their own are not linked by a
; rule that takes both; meeting 5 in one leaves the other's variable free.
!(bind! &apart (new-space))
!(add-atom &apart (left $p))
!(add-atom &apart (right $q))
!(apart-count (collapse (transform &apart (, (take (left $l)) (take (right $r)) (let $v (pack ($l))))
                          (both $v (k $r)) &apart)))
!(apart-made (show &apart))
!(apart-bound (collapse (transform &apart (take (both (tuple $a) (k 5))) (bound $a))))

; A read can see an open fact and a ground one that matches it. Both
; answers survive. Taking just the open fact leaves both copies of b.
!(bind! &rows (new-space))
!(add-atom &rows (s b))
!(add-atom &rows (s $x))
!(add-atom &rows (s b))
!(add-atom &rows (s c))
!(reads (collapse (transform &rows (s $v) (out $v))))
!(took (collapse (transform &rows (once (, (take (s $v)) (let True (is-var $v)))) hit)))
!(left (collapse (get-atoms &rows)))

; The result binds the stored variable to b. Its source is still (p $x).
!(bind! &join (new-space))
!(add-atom &join (p $x))
!(add-atom &join (q b))
!(add-atom &join (p z))
!(one (collapse (transform &join (unique (p b)) hit)))
!(joined (collapse (transform &join (collect (take (, (p $v) (q $v))) $pairs) (got $pairs))))
!(other (collapse (get-atoms &join)))

; A joint read of the one open row prevents taking it in the same firing.
; With two copies, an ordinary read and take can share the space.
!(bind! &u (new-space))
!(add-atom &u (q b $x))
!(add-atom &u (s b))
!(read-only (collapse (transform &u (unique (, (q $y d) (s $y))) (saw $y))))
!(clash (collapse (transform &u (, (unique (, (q $y d) (s $y))) (take (q b $z))) fired)))
!(kept (collapse (match &u (q b $v) (kept $v))))
!(add-atom &u (q b $x))
!(spare (collapse (transform &u (, (q b d) (take (q b $z))) fired)))
!(last-copy (collapse (match &u (q b $v) (kept $v))))

; Two rows may unify and still be distinct takes. Only one can use (q $x a).
!(bind! &s (new-space))
!(add-atom &s (q b a))
!(add-atom &s (q b a))
!(add-atom &s (q $x a))
!(made (collapse (transform &s (, (take (q d $x)) (take (q b $x))) (won $x))))
!(after (collapse (get-atoms &s)))
