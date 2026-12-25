!(import-as! &self saturation gc)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
; One equality depends on a second literal. Select two jobs by age,
; then resume the saved search using the weight policy.
!(bind! &sig (quote (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (r 1)))))
!(bind! &roots (quote (((Pos (eq (f $x) (g $x))) (Pos (t $x))) ((Neg (p (f a))))
                   ((Pos (p (g a)))) ((Neg (t a))))))
!(bind! &start (gc:seed decreasing &sig &roots))
!(bind! &pause (gc:advance gc:oldest 2 &start))
!(gc:report &sig &roots &pause)
!(bind! &out (gc:advance gc:lightest 12 &pause))
!(gc:report &sig &roots &out)

; The same proof is not a refutation after a required parent changes.
!(let (FoundProof $steps) &out
    (check:refutation &sig (quote (((Pos (eq (f $x) (g $x))) (Pos (t $x))) ((Neg (p (f a))))
                   ((Pos (p (g a)))) ((Neg (t b))))) $steps))

; Resolution alone does not close this example.
!(gc:search resolution gc:balanced 12 &sig &roots)
