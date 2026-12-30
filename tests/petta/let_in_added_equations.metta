; A running program can add an equation that holds a let. When the equation is
; used, the variable of the let has its value wherever the equation reads it.
(= (teach plain) (add-atom &self (= (recipe plain) (let $dough (knead flour) (bake $dough)))))
(= (teach choice) (add-atom &self (= (recipe choice) (if (== 1 2) none (let $dough (knead rye) $dough)))))
(= (teach twice) (add-atom &self (= (recipe twice) (if (== 1 1) (let $dough (knead oats) (both $dough $dough)) none))))
(= (teach steps) (add-atom &self (= (recipe steps) (if (== 1 1) (let* (($dough (knead corn)) ($loaf (bake $dough))) (serve $loaf $dough)) none))))
(= (teach outside) (add-atom &self (= (recipe outside) (if (== 1 1) (both (let $dough (knead bran) mixed) $dough) none))))
(= (teach unread) (add-atom &self (= (recipe unread) (if (== 1 1) (let $dough (superpose (1 2 3)) baked) none))))
(= (all-recipes) (collapse (let $which (superpose (plain choice twice steps outside unread)) ($which (recipe $which)))))
(= (teach-all) (collapse (teach (superpose (plain choice twice steps outside unread)))))

; One equation of the function calls Prolog.
(= (recipe (from $book)) (callPredicate (Predicate (atom $book))))
!(teach-all)
!(all-recipes)

; The function has many equations, and changes after it has been used.
(= (write-down $n) (if (== $n 0) done (let $_ (add-atom &self (= (recipe (page $n)) (text $n))) (write-down (- $n 1)))))
!(write-down 80)
!(recipe (page 7))
(= (teach late) (add-atom &self (= (recipe late) (if (== 1 2) none (let $dough (knead spelt) (both $dough $dough))))))
!(teach late)
!(recipe late)
!(all-recipes)
; Such an equation read as data, and added to another space.
!(match &self (= (recipe choice) $body) $body)
!(let $_ (match &self (= (recipe late) $body) (add-atom &copy (= (recipe late) $body))) (match &copy (= (recipe late) $body) $body))
