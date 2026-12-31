; An argument with a weight is no plain data where the weights are words: it is evaluated
; before a rule is looked for. In the other profiles it is data like any other.
(= (chosen a) c)
(= (chosen a) d)
(= (chosen b) a)
(= (chosen c) a)
!(chosen b)
!(chosen (weight:where b 2))
!(collapse (chosen (weight:where b 2)))
!(let $x (weight:where b 2) (chosen $x))
!(chosen (unknown b 2))
