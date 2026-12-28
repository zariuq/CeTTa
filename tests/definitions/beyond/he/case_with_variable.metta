; Variables bound by a call inside case.
(= (f 1) one)
(= (f 2) two)
!(case (f $x) ((one (got $x)) ($y (other $y $x))))
