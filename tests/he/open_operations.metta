; An application whose operation is still a variable stays as it is, also
; where an equation has an expression for its operation. Once the operation is
; known, the equations apply.
(= ((add $a) $b) (sum $a $b))
(= (((add3 $a) $b) $c) (sum3 $a $b $c))
(= ($f zero) (at-zero $f))
(= (twice $f $x) ($f ($f $x)))

!($f 5)
!(P ($f 5))
!(($f 1) 5)
!((($f 1) 2) 3)
!($f zero)
!(let $r ($f 5) (got $r))
!(chain (eval ($f 5)) $r (got $r))
!(metta ($f 5) %Undefined% &self)
!(case ($f 5) (((sum $a $b) reduced) ($_ kept)))
!(twice $f 5)

!((add 1) 5)
!((add $u) 5)
!(((add3 1) 2) 3)
!(g zero)
!(twice (add 1) 5)
!(let $f (add 9) ($f 2))
