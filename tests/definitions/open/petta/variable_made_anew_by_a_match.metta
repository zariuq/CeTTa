; two matches of one atom give two variables
(foo $x)
!(let $a (match &self (foo $u) $u) (let $b (match &self (foo $v) $v) (== $a $b)))
