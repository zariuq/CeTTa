!(import! &self observe)
!(import! &self clauses (eq))
!(import-as! &self model-reading reading)
!(import-as! &self "exchange_world.metta" unary)
!(bind! &x (unary:first))
!(bind! &y (unary:second))
!(bind! &nf (Normal UnitKBO))
!(bind! &not-separable (observe:refute (unary:ask SomeFinite &y) 40))
!(observe:replay (unary:ask &nf &x) (observe:reduce (unary:ask &nf &x) 40) 0)
!(observe:replay (unary:ask &nf &y) (observe:reduce (unary:ask &nf &y) 40) 0)
!(observe:replay (unary:ask SomeFinite &x) (unary:send SomeFinite &x (Witness (unary:swap))) 0)
!(observe:replay (unary:ask SomeFinite &y) &not-separable 0)
!(observe:replay (unary:ask SomeFinite &x) &not-separable 0)
!(observe:replay (unary:ask Entails &x) (unary:send Entails &x (Counter (unary:one))) 0)
!(observe:replay (unary:ask Entails &y) (unary:send Entails &y (Counter (unary:swap))) 0)
!(observe:replay (unary:ask (In (unary:swap)) &y)
    (reading:start (unary:ask (In (unary:swap)) &y) 0 0) 0)
; One law can hide a pair that undoes each other. With y = x this one says
; D(S(x)) = x, where S(x) is x*x and D(x) is x*(x*x). On finitely many
; elements S(D(x)) = x as well.
!(bind! &square (observe:ask revision1 (quote (Signature ((* 2) (c 0)) ()))
    (quote (((Pos (eq (* (* $x $y) (* (* $y $y) (* $y $y))) $x))))) () SomeFinite
    (quote (Neg (eq (* (* c (* c c)) (* c (* c c))) c)))))
!(observe:replay &square (observe:refute &square 40) 0)
