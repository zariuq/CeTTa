!(import! &self checker)
!(import! &self article)
!(import-as! &self mathematics math)
!(import! &self image)
(: sample (Definition Nat zero))

; Keep only the proof. Ask for the type and the expanded program
; in the current Space and in an immutable copy of its mathematics.
!(bind! &reader (checker:open DependentProofs))
!(bind! &proof
   (let* (($q (article:question &self (quote (Ref sample)) 3))
          ((Certified DependentProofs (has $p $term $type)) (article:certify Dependent $q 60000)))
     $p))
!(bind! &source (math:freeze))
!(bind! &home (search (amb (type:infer (Ref sample)) (type:elaborate (Ref sample)))))
!(bind! &saved (module:search &source (quote (amb (type:infer (Ref sample))
                                               (type:elaborate (Ref sample))))))
!(take &home 1)
!(take &saved 1)
!(bind! &cut (image:work &saved))

; Extending the home signature invalidates its search. Check the
; new declaration and compare the old proof with the current claim.
!(add-atom &self (quote (: extra (Definition Nat (succ zero)))))
!(let* (((Ready $ask) &reader)
        ($p &proof)
        ((has $x $t) (article:question &self (quote (Ref sample)) 3)))
    (Extended (take &home 1) (type:infer (Ref extra)) (take &saved 1)
              ($ask (quote (For (has $p $x $t) 250000)))))

; Now change sample. Restore the outstanding work and compare its
; answer with the statement read from the proof and the new term.
!(remove-atom &self (quote (: sample (Definition Nat zero))))
!(add-atom &self (quote (: sample (Definition Nat (succ zero)))))
!(let* (((Ready $ask) &reader)
        ($p &proof)
        ((Page ((Elaborated $a $old)) complete) (take (image:restore-work &cut) 1))
        ((Inferred $page (has $q $x $t)) ($ask (quote (Infer (has $p) 250000))))
        ($claim (article:question &self (quote (Ref sample)) 3))
        ((has $now $type) $claim)
        ((Certified $current $new) (article:certify Dependent $claim 60000)))
    (Revised (Stored $old) (Recovered (== $q $p) (== $x $old) (== $t $a))
             (Now $now) (SameType (== $type $t))
             (OldProof ($ask (quote (For (has $p $now $type) 250000))))
             (NewProof ($ask (quote (For $new 250000))))))
