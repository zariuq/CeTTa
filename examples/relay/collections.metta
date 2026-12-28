; A collection pattern observes residuals, not just selected elements.
; The exploration identifies equal final states, not proof occurrences.
!(transform:outcomes (quote ((step one) (native-binder lam) (rewrite pick (box (bag $x (@rest $r))) ~> (got $x $r)) (box (bag a b a)))) "")

!(transform:outcomes (quote ((step one) (native-binder lam) (rewrite pick (box (set $x (@rest $r))) ~> (got $x $r)) (box (set a b a)))) "")

!(transform:outcomes (quote ((step one) (native-binder lam) (rewrite pick (box (vec $x (@rest $r))) ~> (got $x $r)) (box (vec a b a)))) "")

!(transform:outcomes (quote ((step one) (native-binder lam) (Request (x. (y. (pair x y)))) (transform flip (take (Request (a. (b. (@apply $f b a))))) (make (Answer (@apply $f Left Right)))))) "")
