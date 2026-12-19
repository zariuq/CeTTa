; an alternative runs to its end, with what it changes and prints, before the next one begins
!(let $x (superpose ((println! a) (println! b))) (println! (item $x)))
!(let $_ (superpose ((add-atom &self (seen 1)) (add-atom &self (seen 2)))) (collapse (match &self (seen $n) $n)))
!(let $x (superpose (1 2 3)) (let $_ (change-state! last $x) (pair $x (get-state last))))
!(collapse (let $x (superpose (1 2)) (let $_ (println! (in $x)) $x)))
(= (two) (println! first))
(= (two) (println! second))
!(let $_ (two) (println! after))
