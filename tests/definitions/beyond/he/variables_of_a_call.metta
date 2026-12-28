; A rewrite binds the variables of the call, and has new ones of its own at each use.
(= (f 1) one)
(= (f 2) two)
(= (new) (some $x))
!((f $x) $x)
!(let $r (f $x) ($r $x))
!((new) (new))
!(let $l (collapse (f $x)) ($l $x))
