; A list that starts with a function's name is a value here, not a call.
(= (boom $a $b) (CALLED $a $b))
(= (two $s $p) (got $s $p))
(= (tail $s) (let $t (cdr-atom $s) (two $t (repr 1))))
!(println! (tail (a boom 4 5)))
!(let $t (cdr-atom (a boom 4 5)) (println! (got $t (repr 1))))
!(println! (read (sread "(+ 1 2)")))
!(add-atom &self (kept (cdr-atom (a boom 4 5))))
!(match &self (kept $t) (println! (kept $t)))
