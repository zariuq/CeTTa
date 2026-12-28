; A computed cell has no call until the argument list is complete.
!(let $p (cons progn (cons (quote (println! must-stay-data)) (cons 2 3))) (eval $p))
!(let $p (cons prog1 (cons (quote (println! must-stay-data)) (cons 2 3))) (eval $p))
!(let $p (cons if (cons True (cons 5 $tail))) (eval $p))
!(let $p (cons (quote (println! must-stay-data)) (cons 1 3)) (eval $p))
!(let $p (cons progn (cons (quote (println! first)) (cons 2 ()))) (eval $p))
!(let $p (cons prog1 (cons 1 (cons (quote (println! second)) ()))) (eval $p))
