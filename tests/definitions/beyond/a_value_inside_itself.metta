; No value is a part of itself, neither at once nor by way of another.
!(let $x (f $x) $x)
!(let ($x $y) ((f $y) (g $x)) (got $x $y))
!(let ($x $x) (1 (g $x)) (got $x))
!(let ($x $y) ((f $y) (g $z)) (got $x $y))
(eq $u $u)
!(match &self (eq $x (h $x)) $x)
!(match &self (eq $x (h $y)) (got $x $y))
