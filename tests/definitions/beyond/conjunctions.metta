; A match can ask for several atoms at once.
(parent a b)
(parent b c)
(parent b d)
!(match &self (, (parent $x $y) (parent $y $z)) (grand $x $z))
!(match &self (, (parent a $y)) $y)
!(match &self (,) nothing-asked)
!(match &self (, (parent $x $y) (parent $y $x)) loop)
