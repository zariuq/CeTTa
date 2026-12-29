!(import! &self article)
!(import! &self checker)
!(import! &self develop (by-term by-symmetry))
!(import! &self identity (sym))

; Give a measurement and evidence about that very measurement to f.
!(bind! &sensor (quote (Pi n Nat (Pi p (Id Nat n n) Nat))))
!(bind! &T (let $S &sensor (quote (Pi f $S Nat))))
(= (send $value $at)
   (let $S &sensor (quote (fn f $S (App (App f $value) (Refl $at))))))
!(bind! &a (send zero zero))
!(bind! &b (send (quote (Ann Nat zero)) zero))
!(bind! &c (send (quote (succ zero)) (quote (succ zero))))
!(bind! &wrong (send (quote (succ zero)) zero))

!(let* (($T &T) ($a &a) ($b &b) ($c &c) ($bad &wrong))
    (Calls (Original (car-atom (type:equal $T $a $b)))
           (Changed (car-atom (type:check $c $T)) (car-atom (type:equal $T $a $c)))
           (WrongEvidence (car-atom (type:check $bad $T)))))

!(bind! &proof
   (let* (($T &T) ($a &a) ($b &b)
          ((Certified DependentProofs (agrees $p $t $x $y))
               (article:certify Dependent (quote (agrees $T $a $b)) 120000)))
     $p))

; The two calls agree. Their written forms still matter to the proof.
!(let* (((Ready $ask) (checker:open DependentProofs))
        ($p &proof)
        ((Inferred $page (agrees $q $t $x $y)) ($ask (quote (Infer (agrees $p) 2000000)))))
    (Recovered (SameProof (== $q $p)) (SameType (== $t &T))
      (OriginalCalls (== $x &a) (== $y &b))
      (SameText (== $x $y))
      (Reflexive (car-atom (type:equal $t $x $x)))
      (OldProof ($ask (quote (For (agrees $p $t $x $x) 2000000))))))

; Publish a proof in the other direction and inspect the exact statement.
!(let* (($T &T) ($a &a) ($b &b))
   (by-term &self (quote (same-reading () (Id $T $a $b) (Refl $a)))))
!(by-symmetry &self other-way same-reading)
!(let* (($T &T) ($a &a) ($b &b)
        ((Definition $target $method) (match &self (: other-way $d) $d)))
   (Reverse (== $target (quote (Id $T $b $a)))
            (car-atom (type:check (Ref other-way) $target))))
