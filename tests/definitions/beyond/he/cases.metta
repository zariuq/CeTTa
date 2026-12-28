; The first pattern that meets a result; and Empty for none.
!(case (+ 1 1) ((1 one) (2 two)))
!(case (empty) ((1 one) (Empty none)))
!(case Empty ((Empty none) ($x (some $x))))
!(case 5 ((1 one)))
