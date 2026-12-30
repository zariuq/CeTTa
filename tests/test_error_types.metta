; Error type coverage

; IncorrectNumberOfArguments
(: binary-fn (-> Number Number Number))
(= (binary-fn $x $y) (+ $x $y))
!(assertEqualToResult (binary-fn 1) ((Error (binary-fn 1) IncorrectNumberOfArguments)))

; BadArgType on typed function
(: typed-add (-> Number Number Number))
(= (typed-add $x $y) (+ $x $y))
!(assertEqualToResult (typed-add 1 "hello") ((Error (typed-add 1 "hello") (BadArgType 2 Number String))))

; Without a declared type no number of arguments is wrong: a call that no
; equation takes stays as it is, also where later equations take more.
(= (untyped-fn a) b)
(= (untyped-fn a) c)
(= (untyped-fn $x $y $z) d)
!(untyped-fn)
!(untyped-fn a)
!(untyped-fn a a)
