; Match and transform must agree on two independent captures of the same
; variable spelling. A take consumes the open row which gave the answer.
!(import! &self (library lib_transform))
!(bind! &s (new-space))
(= (fresh) (cell $x))
(= (separate (cell $x) (cell $y)) (pair $x $y))
(= (tied (cell $x)) (pair $x $x))
!(let $p (separate (fresh) (fresh)) (add-atom &s $p))
!(collapse (match &s (pair cat dog) different))
!(collapse (transform &s (read (pair cat dog)) different))
!(collapse (transform &s (take (pair cat dog)) separate))
!(let $v (collapse (get-atoms &s)) (size-atom $v))

; A repeated capture cannot supply two distinct values.
!(let $p (tied (fresh)) (add-atom &s $p))
!(collapse (transform &s (take (pair cat dog)) wrong))
!(collapse (transform &s (take (pair cat cat)) same))
!(let $v (collapse (get-atoms &s)) (size-atom $v))

; Each firing removes one copy, even when two independent calls
; supplied variants of the same open row.
!(bind! &p (new-space))
(= (put) (add-atom &p (who $x)))
!(put)
!(put)
!(collapse (transform &p (take (who bob)) hit))
!(let $v (collapse (get-atoms &p)) (size-atom $v))

; Unique and collect answer with the instantiated pattern but consume
; the stored row. A joint take needs enough physical rows before it can
; keep the answer, even when the two parts have different instances.
!(bind! &u (new-space))
!(add-atom &u (p $x))
!(collapse (transform &u (unique (read (p 1))) hit))
!(collapse (transform &u (unique (take (p 1))) hit))
!(let $r (collapse (get-atoms &u)) (size-atom $r))
!(bind! &c (new-space))
!(add-atom &c (p $x))
!(collapse (transform &c (collect (take (p 1)) $xs) $xs))
!(let $r (collapse (get-atoms &c)) (size-atom $r))
!(bind! &j (new-space))
!(add-atom &j (q 1))
!(add-atom &j (p $x))
!(collapse (transform &j (unique (read (, (p $z) (q $z)))) (found $z)))
!(collapse (transform &j (collect (take (, (p $z) (q $z))) $xs) $xs))
!(let $r (collapse (get-atoms &j)) (size-atom $r))
!(bind! &a (new-space))
!(add-atom &a (p $x))
!(collapse (transform &a (collect (take (, (p 1) (p 2))) $xs) $xs))
!(let $r (collapse (get-atoms &a)) (size-atom $r))
!(add-atom &a (p $y))
!(collapse (transform &a (collect (take (, (p 1) (p 2))) $xs) $xs))
!(let $r (collapse (get-atoms &a)) (size-atom $r))
