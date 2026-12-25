!(import-as! &self language lang)
; One declaration compiler handles contextual beta and arithmetic.
!(bind! &lam
  (lang:compile
    (quote (Language Needs
      ((Binders Terms (AbtSignatures
         (AbtNames (SymbolPrefix "?"))
         (AbtSignature Abs (Fields pat body) (BindPattern pat (Scope body)))
         (AbtSignature Use (Fields fn arg) Bind0)))
       (Demand Use (seq fn))
       (Rewrite beta (Use (Abs ?x (ctx $body ?x)) $arg) (run (ctx $body $arg))))))))
!(lang:run &lam (quote (Use (Abs ?y (Pair ?y ?y)) (amb blue red))))
!(lang:change &lam (quote (Demand Use (seq fn))) (quote (Demand Use (seq fn arg))))
!(lang:run &lam (quote (Use (Abs ?y (Pair ?y ?y)) (amb blue red))))

!(bind! &arith
  (lang:compile (quote (Language Peano
    ((Rewrite base (add Z $x) $x)
     (Rewrite step (add (S $n) $x) (S (add $n $x)))
     (Rewrite eqZ (even Z) True)
     (Rewrite eqS (even (S $n)) (not (even $n))))))))
!(lang:run &arith (quote (add (S (S Z)) (S Z))))
!(lang:run &arith (quote (even (S (S Z)))))
!(add (S Z) (S Z))
