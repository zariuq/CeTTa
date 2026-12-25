; A CLP(FD) call with an argument still open posts its constraint, with
; Prolog and without: a function answers a value still open, a relation
; answers true. A non-integer is a domain error, and a zero divisor has no
; answer whatever the other argument is.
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
!(row "(#mod $x 0)" (catch (#mod $x 0)))
