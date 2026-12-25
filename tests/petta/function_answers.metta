; A function answers what its body returns, once for each time.  A body without an answer gives none, and neither does a
; chain: NoReturn is said of an answer that is not returned.
!(collapse (function (return 7)))
!(collapse (function (chain (eval (superpose (1 2))) $x (return $x))))
!(collapse (function (chain (eval (superpose ())) $x (return $x))))
!(function (chain (eval (superpose ())) $x (return $x)))
!(chain (eval (superpose ())) $x (got $x))
!(collapse (function (if True (return a) (return b))))
!(collapse (function (+ 1 2)))
