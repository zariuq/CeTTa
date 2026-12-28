; A path p on small types is used at a larger carrier. The result
; type depends on the very proof passed to the function.
!(import! &self judgment)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &low (quote (Id (Sort 0) Nat Nat)))
!(bind! &high (quote (Id (Sort 1) Nat Nat)))
!(bind! &question
  (let* (($A &low) ($B &high) ($family (quote (Pi q $B (Sort 2)))))
    (quote (Has
      (fn p $A (fn P $family (fn f (Pi q $B (App P q)) (App f p))))
      (Pi p $A (Pi P $family (Pi f (Pi q $B (App P q)) (App P p))))))))
!(bind! &route (judgment:translate &m &question 500000))

; Neither half of this change is optional.
!(let (Translation $key (Has $t $a) (Has $u $b) $article) &route
   (Replay
     (== &route (judgment:check-translation &m &question (Has $u $b) $article 500000))
     (judgment:check-translation &m &question (Has $t $b) $article 500000)
     (judgment:check-translation &m &question (Has $u $a) $article 500000)))
; Supply a family of loops and the reflexive loop at each point.
!(let* (((Translation $key $source (Has $u $b) $article) &route)
        ($B &high))
   (type:normal (App (App (App (Ann $b $u) (Refl Nat))
       (fn q $B (Id $B q q))) (fn q $B (Refl q)))))
