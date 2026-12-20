!(assertEqual (if-decons-expr (alpha beta) $head $tail $head fallback) alpha)
!(assertEqual (if-decons-expr () $head $tail $head fallback) fallback)

!(assertEqual (if-error (Error boom fail) yes no) yes)
!(assertEqual (if-error boom yes no) no)

; return-on-error is minimal MeTTa: under eval it answers (return (return X))
; for Empty or an error, so the chain's template returns X from the function.
!(assertEqual (function (chain (eval (return-on-error Empty later)) $x $x)) Empty)
!(assertEqual (function (chain (eval (return-on-error (Error boom fail) later)) $x $x)) (Error boom fail))
; A minimal chain holds ordinary source syntax; eval explicitly invokes it.
!(assertEqual (function (chain (eval (return-on-error ok later)) $x (return $x))) later)

!(assertEqual (is-function (-> A B)) True)
!(assertEqual (is-function Atom) False)

!(assertEqual (match-types Number Number yes no) yes)
!(assertEqual (match-types Number Bool yes no) no)
!(assertEqual (match-types Atom Bool yes no) yes)

!(assertEqual (first-from-pair (left right)) left)
!(assertEqualToResult (first-from-pair single)
  ((Error (first-from-pair single) "incorrect pair format")))

!(assertEqual (match-type-or False Number Number) True)
!(assertEqual (match-type-or False Number Bool) False)
!(assertEqual (noreduce-eq (+ 1 2) (+ 1 2)) True)
!(assertEqual (noreduce-eq (+ 1 2) 3) False)

!(bind! &tmp (new-space))
!(assertEqual (add-atoms &tmp (a b)) ())
!(assertEqual (collapse (match &tmp $x $x)) (a b))
