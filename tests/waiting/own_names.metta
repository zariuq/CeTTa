; Without the library its names are any program's own.
(= (first-of $a $b) $a)
(= (choose $a $b) (first-of $a $b))
(= (await $x) (slept $x))
(= (whenever $x) (always $x))
(= (waiting $x) (asleep $x))
!(let $x (choose 1 2) (println! (one $x)))
!(let $x (await 3) (println! (two $x)))
!(let $x (whenever 4) (println! (three $x)))
!(let $x (waiting 5) (println! (four $x)))
; and undefined they are words
!(let $x (else 6 7) (println! (five $x)))
