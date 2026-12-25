; A single question can ask for proof from the roots or evaluation in a table.
!(import-as! &self model-reading reading)
!(bind! &s (quote (Signature ((a 0)) ((p 1) (q 1)))))
!(bind! &r (quote (((Pos (p a))) ((Neg (p $x)) (Pos (q $x))))))
!(bind! &q (reading:ask v1 &s &r () Entails (quote (Pos (q a)))))
!(bind! &hold (reading:start &q 1 0))
!(bind! &seal (reading:resume &q &hold 10 0))
!(bind! &proof (reading:resume &q &seal 0 3000000))
!(bind! &next (reading:ask v2 &s (cdr-atom &r) () Entails (quote (Pos (q a)))))
!(reading:replay &q &proof 3000000)

; Drop p(a), keep the implication. A surviving line can be reused.
!(reading:replay &next &proof 3000000)
!(let (Revision $gaps $pending) (reading:revise &next &proof (Gone 0))
   (let (Undetermined $open) (reading:resume &next $pending 10 3000000)
     (Unsettled $gaps)))

; Both models satisfy the remaining non-unit clause. They disagree on q(a).
!(bind! &yes (quote (Model 1 ((a (0))) ((p (False)) (q (True))))))
!(bind! &no (quote (Model 1 ((a (0))) ((p (False)) (q (False))))))
!(bind! &left (reading:ask v2 &s (cdr-atom &r) () (In &yes) (quote (Pos (q a)))))
!(bind! &right (reading:ask v2 &s (cdr-atom &r) () (In &no) (quote (Pos (q a)))))
!(bind! &ev (reading:start &left 0 0))
!(reading:replay &left &ev 0)
!(reading:replay &right &ev 0)
!(reading:replay &right (reading:start &right 0 0) 0)
