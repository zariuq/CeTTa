; One equation of a dependent fold. There is a data field
; between the two children. Methods receive both recursive results
; after all four fields. The written cases are in reverse order.
!(import! &self induction)
!(import-as! &self mathematics math)
!(import! &self family)
(: Orchard (Inductive 0 (Pi i Nat (Sort 0))
   (Constructors
      (leaf (Pi i Nat (Pi v Nat (Orchard i))))
      (fork (Pi n Nat (Pi left (Orchard n) (Pi weight Nat
               (Pi right (Orchard n) (Orchard (succ n))))))))))
!(bind! &orchard (math:freeze))

!(bind! &pair (quote (IndG Orchard (Params) (fn n (fn x (Sigma i Nat Nat)))
 (Cases
   (Case fork (fn n (fn l (fn v (fn r (fn a (fn b (Pair (Fst a) (Fst b)))))))))
   (Case leaf (fn i (fn v (Pair v i)))))
 (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))))
!(bind! &layer (induction:open &orchard &pair 60000))
!(induction:replay &orchard &pair &layer 60000)

; Show what remains before running either subcall.
!(map-atom (induction:pending &layer)
   (At $path (Contextual 0 (IndG $name $ps $m $cases $is $child)))
   (At $path (family:render $child)))
(= (layer-equal $m $opening)
   (case (induction:compare $m $opening)
     (((Judged $sig $req $verdict) $verdict)
      ($other $other))))
!(layer-equal &orchard &layer)
!(let (Opened $source $residual $question $evidence) &layer
    (module:query &orchard (quote (type:normal $residual))))

; Here the pending calls move under a new binder.
!(bind! &function (quote (IndG Orchard (Params) (fn n (fn x (Pi z Nat (Sigma i Nat Nat))))
  (Cases (Case leaf (fn i (fn v (fn z Nat (Pair v z)))))
    (Case fork (fn n (fn l (fn v (fn r (fn a (fn b
      (fn z Nat (Pair (Fst (App a z)) (Snd (App b z))))))))))))
  (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))))
!(bind! &under (induction:open &orchard &function 60000))
!(layer-equal &orchard &under)
!(let (Opened $source $residual $question $evidence) &under
    (module:query &orchard (quote (type:normal (App $residual (succ (succ (succ zero))))))))

; A motive depending on the index. This method uses neither hypothesis.
!(bind! &path (quote (IndG Orchard (Params) (fn n (fn x (Id Nat n n)))
  (Cases (Case leaf (fn i (fn v (Refl i))))
    (Case fork (fn n (fn l (fn v (fn r (fn a (fn b (Refl (succ n))))))))))
  (Indices (succ zero)) (fork zero (leaf zero (succ zero)) zero (leaf zero (succ (succ zero)))))))
!(bind! &constant (induction:open &orchard &path 60000))
!(layer-equal &orchard &constant)
!(let (Opened $source $residual $question $evidence) &constant $residual)
