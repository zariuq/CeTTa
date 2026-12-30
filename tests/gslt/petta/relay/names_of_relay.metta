; unify and if-equal are syntax in Relay, and in PeTTa a library defines them. Here the
; program does. The functions get other names, because they are only called.
(= (unify $a $b $then $else) (if (== $a $b) $then $else))
(= (if-equal $a $b $then $else) (if (== $a $b) $then $else))
(= (both $a $b) (if-equal $a $b (same $a) (other $a $b)))
!(unify (f 1) (f 1) (+ 1 1) no)
!(unify (f 1) (g 1) yes (+ 2 2))
!(both 1 1)
!(both 1 2)
!(if-equal (+ 1 1) 2 (if-equal 3 4 inner outer) no)
