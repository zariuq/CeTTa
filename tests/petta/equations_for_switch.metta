; Where the program has equations for `switch` with two arguments, a call of it
; is theirs: its arguments are evaluated and its answers are the equations'.
(= (switch $v $arms) (chosen $v $arms))
!(switch (+ 1 1) ((2 (+ 1 2)) (3 no)))
!(let $v (cons + (1 1)) (switch $v ((2 yes))))
(= (asked $v) (switch $v ((1 one))))
!(asked (+ 0 1))
