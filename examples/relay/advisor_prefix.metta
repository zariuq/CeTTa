; Reflective higher-order advisor across four frozen mathematical modules:
;   advise : Pi policy : (Nat -> Nat). Pi obs : Nat.
;              Sigma picked : Nat. Sigma score : Nat. Id Nat score (App policy picked)
; Fixed prefix-call shape:
;   &call      := (Call (Ref advise) ((App (Ref add) (Ref bonus))) ((Ref reading)))
;   &call-edit := (Call (Ref advise) ((App (Ref add) (succ (Ref bonus)))) ((Ref reading)))
; Modules:
;   - &v1 : base (advise = succ obs, reading = 0, bonus = 2) -> residual &res-v1, value (1, 3).
;   - &v2 : deferred input edit (reading = 1) -> SAME residual &res-v1, value shifts to (2, 4).
;   - &v3 : rule edit (advise = App policy obs) -> NEW residual &res-v3 (&res-v1 rejected), value (2, 4).
;   - &v4 : opaque rule edit (advise Opaque) -> still type-checks, residual rejected, neutral normal form.

!(import-as! &self mathematics math)

(= (advise-type)
   (quote (Pi policy (Pi x Nat Nat)
            (Pi obs Nat
              (Sigma picked Nat
                (Sigma score Nat
                  (Id Nat score (App policy picked))))))))

(= (make-mod $advise-decl $reading-decl $bonus-val)
   (module:install (quote (Source
     (Record (: add (Definition (Pi a Nat (Pi b Nat Nat))
       (fn a (fn b (IndG Nat (Params) (fn k Nat)
         (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
         (Indices) a))))))
     (Record (: bonus (Definition Nat $bonus-val)))
     (Record $reading-decl)
     (Record $advise-decl)))))

!(bind! &rule-v1 (quote (fn policy (Pi x Nat Nat) (fn obs Nat
  (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked))))
       (Pair (succ obs) (Pair (App policy (succ obs)) (Refl (App policy (succ obs))))))))))

!(bind! &rule-v3 (quote (fn policy (Pi x Nat Nat) (fn obs Nat
  (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App policy picked))))
       (Pair (App policy obs) (Pair (App policy (App policy obs)) (Refl (App policy (App policy obs))))))))))

!(bind! &v1 (let* (($T (advise-type)) ($r &rule-v1))
  (make-mod (quote (: advise (Definition $T $r))) (quote (: reading (Definition Nat zero))) (quote (succ (succ zero))))))
!(bind! &v2 (let* (($T (advise-type)) ($r &rule-v1))
  (make-mod (quote (: advise (Definition $T $r))) (quote (: reading (Definition Nat (succ zero)))) (quote (succ (succ zero))))))
!(bind! &v3 (let* (($T (advise-type)) ($r &rule-v3))
  (make-mod (quote (: advise (Definition $T $r))) (quote (: reading (Definition Nat zero))) (quote (succ (succ zero))))))
!(bind! &v4 (let* (($T (advise-type)) ($r &rule-v1))
  (make-mod (quote (: advise (Opaque $T $r))) (quote (: reading (Definition Nat zero))) (quote (succ (succ zero))))))

!(bind! &method      (quote (App (Ref add) (Ref bonus))))
!(bind! &method-edit (quote (App (Ref add) (succ (Ref bonus)))))
!(bind! &call        (let $m &method      (quote (Call (Ref advise) ($m) ((Ref reading))))))
!(bind! &call-edit   (let $m &method-edit (quote (Call (Ref advise) ($m) ((Ref reading))))))

(= (call->term (Call $f $early $later))
   (let $pre (foldl-atom $early $f $g $x (quote (App $g $x)))
     (foldl-atom $later $pre $g $x (quote (App $g $x)))))

!(bind! &full      (call->term &call))
!(bind! &full-edit (call->term &call-edit))

!(bind! &res-v1 (let $m &method
  (quote (App (fn obs Nat (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App $m picked))))
                               (Pair (succ obs) (Pair (App $m (succ obs)) (Refl (App $m (succ obs)))))))
              (Ref reading)))))

!(bind! &res-v3 (let $m &method
  (quote (App (fn obs Nat (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App $m picked))))
                               (Pair (App $m obs) (Pair (App $m (App $m obs)) (Refl (App $m (App $m obs)))))))
              (Ref reading)))))

!(bind! &res-edit (let $m &method-edit
  (quote (App (fn obs Nat (Ann (Sigma picked Nat (Sigma score Nat (Id Nat score (App $m picked))))
                               (Pair (succ obs) (Pair (App $m (succ obs)) (Refl (App $m (succ obs)))))))
              (Ref reading)))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (check-eq $rev $T $lhs $rhs)
   (let (Judged $_k $_g $r) (App $rev (quote (type:equal $T $lhs $rhs))) (verdict $r)))

(= (norm-val $rev $term)
   (let (Judged $_k $_g (Normal $_t $v)) (App $rev (quote (type:normal $term))) $v))

; --- SUMMARY ---
!(let* (($r1 (math:reviewer &v1)) ($r2 (math:reviewer &v2))
        ($r3 (math:reviewer &v3)) ($r4 (math:reviewer &v4))
        ($f &full) ($fe &full-edit) ($rv1 &res-v1) ($rv3 &res-v3) ($rve &res-edit)
        ((Judged $_1 $_2 (Typed $T1)) (App $r1 (quote (type:infer $f))))
        ((Judged $_3 $_4 (Typed $T2)) (App $r2 (quote (type:infer $f))))
        ((Judged $_5 $_6 (Typed $T3)) (App $r3 (quote (type:infer $f))))
        ((Judged $_7 $_8 (Typed $T4)) (App $r4 (quote (type:infer $f))))
        ((Judged $_9 $_0 (Typed $Te)) (App $r1 (quote (type:infer $fe)))))
   (AdvisorPrefix
     (V1 (Infer Typed) (EqRes1 (check-eq $r1 $T1 $f $rv1))
         (NormFull (norm-val $r1 $f)) (NormRes (norm-val $r1 $rv1)))
     (V2 (Infer Typed) (EqSameRes1 (check-eq $r2 $T2 $f $rv1))
         (NormFull (norm-val $r2 $f)) (NormRes (norm-val $r2 $rv1)))
     (V3 (Infer Typed) (EqNewRes3 (check-eq $r3 $T3 $f $rv3)) (EqOldRes1 (check-eq $r3 $T3 $f $rv1))
         (NormFull (norm-val $r3 $f)) (NormRes (norm-val $r3 $rv3)))
     (MethodEdit (Infer Typed) (EqEditedRes (check-eq $r1 $Te $fe $rve)) (EqOldRes1 (check-eq $r1 $Te $fe $rv1))
         (NormFull (norm-val $r1 $fe)) (NormRes (norm-val $r1 $rve)))
     (V4Opaque (Infer Typed) (EqOldRes1 (check-eq $r4 $T4 $f $rv1))
         (NormFull (norm-val $r4 $f)))))

; --- ARTICLE ---
; V3 changes the rule at V1's original observation. Its result
; coincides with V2's despite following a different method.
!(import! &self interface)
!(import! &self reasons)
!(let* (((Ready $w) (reasons:retain &v1 (Specialize &call) 2000000))
        ((Yield (Reason $used $p) $saved) (App $w Next))
        ((Prefix $old $request (Has $first $type) $proof) $p)
        ((Revised $kept $lost $v) (App $saved (At &v2 2000000)))
        (((Reason $again (Prefix $new $q (Has $second $T) $same))) (App $v Evidence))
        ((Revised $keep (Lost $gone) $changed) (App $v (At &v3 2000000)))
        ((Yield (Reason $names (Prefix $id $ask (Has $third $U) $fresh)) $after) (App $changed Next))
        ($one (norm-val (math:reviewer &v1) $first))
        ($two (norm-val (math:reviewer &v2) $second))
        ($three (norm-val (math:reviewer &v3) $third)))
    (Revision $used
       (NewReading $kept (SameCode (== $first $second)) (SameValue (== $one $two)))
       (NewRule (Lost (map-atom $gone (Drop $s $why) $s))
                (SameCode (== $second $third)) (SameValue (== $two $three)))
       (Opaque (interface:prefix &v4 &call 2000000))))
