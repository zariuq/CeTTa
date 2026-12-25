(= (noted $x) (let $_ (add-atom &self (seen $x)) $x))
(= (one-more $x) (+ $x 1))
(= (learned $x) (let $_ (add-atom &self (= (known) $x)) $x))
