!(import! &self interface)
!(import-as! &self mathematics math)

; A proof is consumed by a user-defined function. Change the function,
; once at the same declared type and once with a different domain.
(= (reader $level $result)
   (module:install (quote (Source
     (Record (: readout (Definition (Pi w (Id (Sort $level) Nat Nat) Nat)
                                    (fn w $result))))))))

!(bind! &old (reader 1 zero))
!(bind! &new (reader 1 (succ zero)))
!(bind! &narrow (reader 0 zero))
!(bind! &client (quote (Has
    (fn p (Id (Sort 0) Nat Nat) (Ref readout p))
    (Pi p (Id (Sort 0) Nat Nat) Nat))))
!(bind! &before (interface:translate-one &old &client 500000))
!(bind! &after (interface:carry &old &new &client &before 500000))
!(interface:replay &new &client &before 500000)
!(interface:carry &new &old &client &before 500000)
!(interface:carry &old &narrow &client &before 500000)

; The proof is shared. Each question about a value runs in its own
; module. In particular the old evaluation need not hold in the new one.
!(let* (((Translation $k $slots $src (Has $t $a) $proof) &before)
        ((Translation $kk $used $req (Has $u $b) $other) &after)
        ($q (quote (type:normal (App (Ann $a $t) (Refl Nat)))))
        ($original (math:review &old $q))
        ((Judged $id $ask $left) $original)
        ((Judged $new $goal $right)
           (math:review &new (quote (type:normal (App (Ann $b $u) (Refl Nat))))))
        ((Judged $sig $comparison (Rejected $reason $claim)) (math:carry &old &new $original)))
    (Revision (SignatureChanged (not (== $k $kk)))
              (SameArticle (== $proof $other))
              (Replayed (== &after (interface:replay &new &client &after 500000)))
              (Before $left) (After $right) (OldValue (Rejected $reason))))
