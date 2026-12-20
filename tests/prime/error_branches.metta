; An error answer is taken by a case branch whose pattern is an Error. A
; variable branch does not take it, and an error that no Error pattern
; matches is the case's answer.
!(collapse (case (Error a b) (((Error $x $y) (caught $y)) ($r (ok $r)))))
!(collapse (switch (Error a b) (((Error $x $y) (caught $y)) ($r (ok $r)))))
!(collapse (case (superpose (1 (Error s m) 3)) (((Error $a $b) (caught $b)) ($r (ok $r)))))
!(collapse (case (Error x y) (((Error a $b) (caught $b)) ($r (ok $r)))))
!(collapse (case (Error x y) (($r (ok $r)))))
