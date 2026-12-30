; A text of something with open variables: PeTTa gives them names, the same one the same.
!(println! (pair $x $y $x))
!(let $t (f $x $y) (repr $t))
(= (same-twice $t) (case (parse (repr $t)) (((p $a $a) yes) ($_ no))))
!(println! (list 1 "two" (three $z)))
(: either (-> $a $b Bool))
!(collapse (get-type either))
!(println! done)
