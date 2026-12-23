; A question that ends in an error is one answer among those of the turn: the rule
; takes what its question allows, and the error ends the run after that.
!(import! &self waiting)
!(bind! &q (new-space))
(= (ok 2) True)
(= (ok 3) True)
(= (ok bad) (Error bad oops))
!(whenever (transform &q (, (take (n $x)) (let True (ok $x))) (println! (took $x))))
!(add-atom &q (n 3))
!(println! before)
!(let $x (superpose ((n bad) (n 2))) (add-atom &q $x))
!(println! not-reached)
