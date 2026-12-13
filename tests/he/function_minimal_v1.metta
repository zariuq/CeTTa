; HE's function runs its body as minimal MeTTa: a non-instruction body is
; data, and only a body that becomes (return X) returns.
(= (ok) (function (chain (eval (+ 1 2)) $x (return $x))))
(= (early) (function (let* (($a 1)) (return $a))))
!(ok)
!(collapse (early))
!(collapse (+ 1 (function (if True (return 0) 5))))
!(collapse (function (chain (+ 1 2) $x $x)))
; A function declared with an Atom result computes its answer with function.
!(import! &self (library json))
!(json:array-items (JsonArray (1 (+ 1 1))))
