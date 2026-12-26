; A value can be evaluated again: its variables are those of the value.
!(let $c (quote (quote (p $y))) (eval $c))
!(let $c (quote (let $z 1 (q $z $y))) (eval $c))
!(let $c (quote (superpose (1 2))) (eval $c))
