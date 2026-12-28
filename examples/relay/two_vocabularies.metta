; The same listener in two vocabularies. In either family a reply r
; selects a child at index r. Plan declares the cases in reverse order.
!(import! &self interface)
!(import-as! &self numerals nat)
!(import-as! &self mathematics math)
(: Dialog (Inductive 0 (Pi at Nat (Sort 0))
   (Constructors
      (doneD (Pi i Nat (Pi out Nat (Dialog i))))
      (listenD (Pi k Nat (Pi next (Pi r Nat (Dialog r)) (Dialog (succ k))))))))
!(bind! &src (math:freeze))
!(bind! &dst (module:install (quote (Source
   (Record (: Plan (Inductive 0 (Pi tick Nat (Sort 0))
      (Constructors
        (askP (Pi k Nat (Pi next (Pi r Nat (Plan r)) (Plan (succ k)))))
        (sendP (Pi at Nat (Pi out Nat (Plan at))))))))))))

; Change the policy, keeping the family fixed.
(= (controller $choose)
 (quote (Has
 (fn k Nat (fn child (Pi r Nat (Dialog r))
  (IndG Dialog (Params) (fn i (fn t Nat))
    (Cases (Case doneD (fn i (fn out out)))
           (Case listenD (fn j (fn f (fn ih (App ih (App $choose j)))))))
    (Indices (succ k)) (listenD k child))))
 (Pi k Nat (Pi child (Pi r Nat (Dialog r)) Nat)))))
!(bind! &client (controller (quote (fn j Nat j))))
!(bind! &next (controller (quote (fn j Nat (succ j)))))

; Ask about the actual controller applied to the successor service.
(= (claim (Has $body $T))
   (quote (Has (fn k Nat (Refl (succ k)))
     (Pi k Nat (Id Nat
       (App (App (Ann $T $body) k) (fn r Nat (doneD r (succ r))))
       (succ k))))))
!(bind! &question (claim &client))
!(bind! &dictionary (quote (Across Dialog Plan ((doneD sendP) (listenD askP)))))
!(bind! &bridge (interface:align &src &dst 1 &dictionary))
(= (run-at (Has $t $T) $input)
   (let (Answers ((Normal Nat $answer)))
        (module:query &dst (quote (type:normal
           (App (App (Ann $T $t) $input) (fn r Nat (sendP r (succ r)))))))
     (nat:read $answer)))

; --- Visits ---
(= (visit $moved $reply)
   (let* (($h (search (run-at $moved (nat:term (+ $r 0)))))
          ($before (take $h 1))
          ($accepted (work:input $h $r $reply)))
      (Visit $before $accepted (take $h 1))))

!(let* (((Aligned $src $dst $map $read $back) &bridge)
        ((Instance $key $moved) (App $read &client))
        ((Instance $other $later) (App $read &next))
        ($old &client)
        ($changed (App $read (claim &next))))
   (Read (== $key $dst) (== (App $back $moved) (quote (Instance $src $old)))
         (visit $moved 2) (visit $later 2)
         (OldProof (car-atom $changed))))

; The target replays the source article and sends it back under the
; original vocabulary. Inspect both the article and the entire packet.
!(let* (((Aligned $src $dst $map $read $back) &bridge)
        ($p (interface:translate-one &src &question 3000000))
        ($q &question)
        ($sent (App $read (quote (Carry $q $p 3000000)))))
    (case $sent
       (((Translation $k $ss $x $y $pf)
         (Receipt (== $k $dst) (== $pf (index-atom $p 5))
           (== $p (App $back (quote (Carry $x $sent 3000000))))))
        ($bad $bad))))

; A different child index defeats the dictionary, despite identical
; names of families, constructors and methods on the receiving side.
!(bind! &change (module:install (quote (Source
   (Record (: Plan (Inductive 0 (Pi tick Nat (Sort 0))
      (Constructors
        (askP (Pi k Nat (Pi next (Pi r Nat (Plan k)) (Plan (succ k)))))
        (sendP (Pi at Nat (Pi out Nat (Plan at))))))))))))
!(interface:align &src &change 1 &dictionary)
