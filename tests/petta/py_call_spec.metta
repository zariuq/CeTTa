; py-call takes a call spec, (path args...), whose arguments are values; any
; other value, a function's result included, matches none of its clauses, so
; the call has no answer.
(= (two) 2)
!(py-call (math.floor 2.5))
!(py-call ("math.floor" 2.5))
!(py-call (str (two)))
!(py-call (str (quote (two))))
!(py-call (repr 1))
!(py-call (size-atom (1 2)))
!(py-call 5)
!(py-call ())
!(py-call time.time)
!(let $f (py-call abs) ($f -2))
!(py-call (abs -3))

; A callable in the callee position is already a value. Its operands
; still run once, with their ordinary alternatives and effects.
(= (invoke $f $x) (py-call ($f $x)))
(= (four) (let $_ (println! operand) 4))
!(let $f (py-call (operator.methodcaller "upper")) (py-call ($f "abc")))
!(let $f (py-call (builtins.getattr "hello" "upper")) (py-call ($f)))
!(let $f (py-call (builtins.getattr (py-call (builtins.int 10)) "__add__"))
   (invoke $f (four)))
!(let $f (py-call (operator.methodcaller "upper"))
   (collapse (py-call ($f (superpose ("hey" "hi"))))))
!(let $f (py-call (operator.methodcaller "upper")) (collapse (py-call ($f (empty)))))
!(let $f (py-call (operator.methodcaller "upper")) ($f "direct"))
!(let $f (py-call (operator.methodcaller "upper")) (py-call (cons-atom $f ("built"))))
