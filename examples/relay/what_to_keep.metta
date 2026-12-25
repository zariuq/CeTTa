; The same branch is visible through two observers. The argument
; type mentions the earlier index even though the body ignores it.
!(import! &self induction)
!(import-as! &self mathematics math)
!(import! &self family)
(: Orchard (Inductive 0 (Pi i Nat (Sort 0))
   (Constructors
      (leaf (Pi i Nat (Pi v Nat (Orchard i))))
      (fork (Pi n Nat (Pi left (Orchard n) (Pi weight Nat
               (Pi right (Orchard n) (Orchard (succ n))))))))))
!(bind! &orchard (math:freeze))

!(bind! &typed (quote (IndG Orchard (Params) (fn n (fn x (Pi p (Id Nat n n) Nat)))
  (Cases (Case leaf (fn i (fn v (fn z (Id Nat i i) zero))))
    (Case fork (fn n (fn l (fn v (fn r (fn a (fn b
      (fn z (Id Nat (succ n) (succ n)) zero)))))))))
  (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))))
!(induction:uses &orchard &typed Raw)
!(induction:uses &orchard &typed Written)
!(let (Opened $e $rest $question $proof) (induction:open &orchard &typed 60000) $rest)

; Two uses of the same recursive result, and none of the other one.
!(bind! &again (quote (IndG Orchard (Params) (fn n (fn x (Sigma i Nat Nat)))
 (Cases
   (Case fork (fn n (fn l (fn v (fn r (fn a (fn b (Pair (Fst a) (Fst a)))))))))
   (Case leaf (fn i (fn v (Pair v i)))))
 (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))))
!(induction:uses &orchard &again Raw)
!(let $opening (induction:open &orchard &again 60000)
    (map-atom (induction:pending $opening)
      (At $address (Contextual 0 (IndG $name $ps $m $cases $is $child)))
      (At $address (family:render $child))))
