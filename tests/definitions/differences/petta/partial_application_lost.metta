; The function part gives the partial application (partial mut ((3))), as the original PeTTa; the engine gives no answer.
; It needs all of: a function that may fail (gen) called in the branch not taken, and a partial application whose
; argument is an expression headed by a variable.
(= (gen $c) (if $c 1))
(= (mut $x $y) (pair $x $y))
(= (part $p) (if (== $p 1) (gen $p) (let $o (+ 1 2) (mut ($o)))))
!(part 2)
