; An argument is computed once for all the equations of its call, also when
; computing it changes a Space: every equation is tried against that one value.
(= (marked) (let $_ (add-atom &self (marker 1)) (A 1)))
(= (pick (A $x)) (got-a $x))
(= (pick (B $x)) (got-b $x))
(= (pick (C $x)) (got-c $x))
!(pick (marked))
!(collapse (match &self (marker $x) $x))
