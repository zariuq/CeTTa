; An integer constraint on an unbound argument is posted, with and without
; Prolog: the call answers at once, and the constraint holds as soon as the
; other arguments have values.  A bound non-integer is a domain error, and a
; zero divisor has no answer, whatever is divided.
(= (row $q $v) ($q $v))

!(row "(#+ $x 2)" (catch (#+ $x 2)))
!(row "(#- 7 $y)" (catch (#- 7 $y)))
!(row "(#* $x $y)" (catch (#* $x $y)))
!(row "(#div 7 $x)" (catch (#div 7 $x)))
!(row "(#// $x 2)" (catch (#// $x 2)))
!(row "(#mod $x 3)" (catch (#mod $x 3)))
!(row "(#min $x 1)" (catch (#min $x 1)))
!(row "(#max 1 $x)" (catch (#max 1 $x)))
!(row "(#< $x 3)" (catch (#< $x 3)))
!(row "(#> 3 $x)" (catch (#> 3 $x)))
!(row "(#= $x 3)" (catch (#= $x 3)))
!(row "(#\\= $x $y)" (catch (#\= $x $y)))
!(row "(#+ $x 1.5)" (catch (#+ $x 1.5)))
!(collapse (#mod $x 0))
!(collapse (#div $x 0))
!(collapse (#// $x 0))
!(collapse (#* $y (#mod $x 0)))

; The value arrives with the last argument, from either side.
!(let $r (#+ $x 2) (let $x 3 (sum $r)))
!(let $r (#+ $x 2) (let $r 7 (addend $x)))
!(let $r (#- 7 $y) (let $y 3 (difference $r)))
!(let $r (#* $x $y) (let ($x $y) (6 7) (product $r)))
!(let $r (#div -7 $x) (let $x 2 (floor $r)))
!(let $r (#// $x 2) (let $x -7 (towards-zero $r)))
!(let $r (#mod $x 3) (let $x -1 (remainder $r)))
!(let $r (#min $x 1) (let $x 5 (least $r)))
!(let $r (#max 1 $x) (let $x 5 (greatest $r)))

; A value the constraint excludes is no answer.
!(collapse (let $t (#< $x 3) (let $x 5 $x)))
!(collapse (let $t (#> $x 3) (let $x 5 $x)))
!(collapse (let $r (#+ $x 2) (let $r 7 (let $x 4 $x))))
!(collapse (let $t (#\= $x $y) (let ($x $y) (1 1) $x)))
!(collapse (let $r (#mod $x $y) (let ($x $y) (5 0) $r)))
