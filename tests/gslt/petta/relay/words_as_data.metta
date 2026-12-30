; A word is a name where it stands as data, also one that is a function elsewhere.
!(test (quote (my append test 1)) (my append test 1))
!(superpose (collapse (+ 1 2)))
(= (named $x) (case $x (((: $a $b) (typed $a $b)) ((-> $a $b) (arrow $a $b)) ($_ other))))
!(named (quote (: x y)))
!(named (quote (-> x y)))
!(named (quote (- x y)))
!(append (1 2) (3))
