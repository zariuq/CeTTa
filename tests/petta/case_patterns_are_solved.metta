; In PeTTa the pattern of an arm of case is an expression: a part headed by a
; function of the program is solved when its arm is tried.
(= (z 1) one)
(= (z 2) two)
(= (many $x) $x)
(= (many $x) 1)
(= (none $x) (empty))
(= (w $x) (mine $x))

!(collapse (case x (((none $v) x) ($v $v))))
!(collapse (case (q 1) (((q (many $v)) found) ((q $v) (value $v)))))
!(collapse (case (q 1) (((q (none $v)) x) ((q $v) (value $v)))))

(= (whole $k) (case $k (((w $a) (found $a)) ((mine $a) (result $a)))))
!(collapse (whole (w 1)))
!(collapse (case (w 1) (((w $a) (found $a)) ((mine $a) (result $a)))))

!(collapse (case one (((z $a) (found $a)) ($other $other))))
!(collapse (case two (((z $a) (found $a)) ($other $other))))
!(collapse (case three (((z $a) (found $a)) ($other $other))))
