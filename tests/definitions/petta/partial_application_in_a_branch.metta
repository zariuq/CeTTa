; a call that lacks an argument is a value, also beside a branch whose function may fail
; and where its argument is an expression headed by a variable
(= (gen $c) (if $c 1))
(= (mut $x $y) (pair $x $y))
(= (part $p) (if (== $p 1) (gen $p) (let $o (+ 1 2) (mut ($o)))))
!(part 2)
