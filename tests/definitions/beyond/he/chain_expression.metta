; chain replaces its variable inside a compound template.
(= (g 1) one)
!(chain (eval (g 1)) $x (p $x))
