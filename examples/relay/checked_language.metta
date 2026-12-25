; A policy selects the next step. The checker sees only the proposed derivation.
!(import! &self beta)
!(import! &self beta (beta-theory walk-again walk-first))
!(import-as! &self inference il)
!(bind! &lang (il:admit (beta-theory)))
!(bind! &program (quote (App (fn u u) (App (fn x (fn y x)) y))))
!(beta:run &lang walk-first 6 &program)
!(beta:run &lang walk-again 6 &program)
!(beta:run &lang walk-again 1 &program)
!(beta:run &lang walk-again 0 &program)
!(bind! &proof (beta:derive &lang walk-again 6 &program))
!(inference:work &proof)
!(== (inference:conclusion &lang &proof) (il:term (quote (Path (App (fn u u) (App (fn x (fn y x)) y)) (fn z y)))))

; A local result can be communicated, but the other presentation must check it.
!(bind! &copy (il:admit (beta-theory)))
!(inference:conclusion &copy &proof)
!(let* (($g (inference:conclusion &lang &proof))
        ($p (inference:article &proof)))
   (Checks (inference:check &copy $g $p 3) (inference:check &copy $g $p 4)))

; Both the claim and offered argument say the free y was captured.
; The proof must still fail at substitution.
!(let (Offer $expected (By beta ($body $arg $expected) ())) (beta:offer (quote (App (fn x (fn y x)) y)))
   (let $fake (quote (fn z z))
     (pair (il:check &lang (quote (Step (App (fn x (fn y x)) y) $fake))
              (quote (By beta ($body $arg $fake) ())))
           (il:check &lang (quote (Step (App (fn x (fn y x)) y) $expected))
              (quote (By beta ($body $arg $expected) ()))))))
!(inference:check &lang malformed (add-atom &self bad))
!(count (reify (match &self bad yes)))
