; One fold. A changed definition, a changed method, then a new
; constructor. Observe the actual next calls as well as their values.
!(import! &self interface)
!(import-as! &self mathematics math)
!(bind! &base (quote (Record (: fuel (Definition Nat zero)))))
!(bind! &plus (quote (Record (: fuel (Definition Nat (succ zero))))))
!(bind! &tag (quote (Record (: note (Definition Nat zero)))))
!(bind! &leaf (quote (stop Track)))
!(bind! &tick (quote (tick (Pi tail Track Track))))
!(bind! &extra (quote (skip (Pi tail Track Track))))
(= (track $rows) (quote (Record (: Track (Inductive 0 (Sort 0) $rows)))))
!(bind! &v1 (module:install (Source &base (track (Constructors &leaf &tick)))))
!(bind! &v2 (module:install (Source &tag (track (Constructors &tick &leaf)) &plus)))
!(bind! &v3 (module:install (Source (track (Constructors &tick &leaf &extra)) &plus)))

!(bind! &common (quote (Case tick (fn t (fn ih (succ ih))))))
(= (fold $branches)
    (quote (IndG Track (Params) (fn t Nat) $branches (Indices))))
!(bind! &head (fold (Cases (Case stop (Ref fuel)) &common)))
!(bind! &next (fold (Cases (Case stop (succ (Ref fuel))) &common)))
!(bind! &wide (fold (Cases (Case stop (succ (Ref fuel))) &common
                         (Case skip (fn t (fn ih ih))))))
!(bind! &subject (quote (tick stop)))

(= (record-result $m (Step $id $call $T $out))
  (let (Judged $k $q (Normal Nat $value)) (math:review $m (quote (type:normal $out)))
    (Result (== $id $k) $value)))

; Changing stop changes the recursive call inside tick, even though
; the method written at tick is unchanged.
!(let* (((Retained $a (Prepared (Dispatch $ka $ha $ta $aa) $f) $rev)
           (interface:retain-layer &v1 &head 0))
        ((Retained $b (Prepared (Dispatch $kb $hb $tb $ab) $g) $rev2)
           (App $rev (At &v2 &head)))
        ((Retained $c (Prepared (Dispatch $kc $hc $tc $ac) $h) $rev3)
           (App $rev2 (At &v2 &next)))
        ((Retained $d (Prepared $D $j) $rev4) (App $rev3 (At &v3 &wide)))
        ((Step $sa $xa $A $ua) (App $f &subject))
        ((Step $sb $xb $B $ub) (App $g &subject))
        ((Step $sc $xc $C $uc) (App $h &subject)))
  (Movement $a $b $c $d
      (NewStamp (not (== $ka $kb)) (== $sa $ka) (== $sb $kb))
      (Arms (== $aa $ab) (== (index-atom $ab 1) (index-atom $ac 1)))
      (Next (== $ua $ub) (== $ub $uc))
      (Values (record-result &v1 (App $f &subject))
              (record-result &v2 (App $g &subject))
              (record-result &v2 (App $h &subject))
              (record-result &v3 (App $j (quote (skip stop)))))))

; A proof about one step may travel even when its value changes.
!(bind! &call (let* (((IndG $name $params $P $cases $is) &head)
                     ($s &subject))
                 (quote (IndG $name $params $P $cases $is $s))))
!(let* (($p (interface:layer &v1 &call (Using ()) 1200000))
        ($q (interface:carry-layer &v1 &v2 &call $p 1200000)))
   (Travel (car-atom $p) (car-atom $q)
     (== $q (interface:replay-layer &v2 &call $q 1200000))
     (interface:replay-layer &v2 &call $p 1200000)
     (interface:carry-layer &v1 &v2 &call (interface:layer &v1 &call (Using (fuel)) 1200000) 1200000)))

; Ask two different questions about the very same call.
!(import! &self reasons)
(= (why $question)
   (let* (($work (reasons:search &v1 $question 1200000))
          ((Page ((Reason $names $p)) $status) (take $work 1))
          ($after (reasons:carry &v1 &v2 $question (Reason $names $p) 1200000)))
     (Using $names $status (After (car-atom $after)))))

!(Why (Next (why (FirstStep &call)))
      (Value (why (reasons:value-claim &v1 &call))))
