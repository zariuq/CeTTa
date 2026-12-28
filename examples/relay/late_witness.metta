; One dependent higher-order method with genuinely varying late witness inputs:
;   decide : Pi policy : (Nat -> Nat).
;            Pi n      : Nat.
;            Pi w      : (Sigma m Nat (Id Nat m (App (Ref read) n))).
;              Sigma choose : (Pi k Nat Nat).
;                Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))
; Exposed layout (for prepare-once runner integration):
;   - &v1 : base (shift=1, read=succ, decide=&rule-v1: k + Fst w)
;   - &v2 : deferred definition edit (shift=2; decide/read/add unchanged; prefix carries!)
;   - &v3 : changed rule (decide=&rule-v3: 2k + Fst w; same type & k=0 witness, shifted k=1!)
;   - &head = (Ref decide), &policy = (fn x Nat (succ (succ x))), &early = (&policy),
;     &open-call = (Call (Ref decide) (&policy) ())
;   - &late-inputs : 5 (n w) pairs covering n=0,1,2, exact duplicate (1, w1),
;                    bare dependent Pair at n=2, and convertible proof at n=0
;   - &wrong-cross : (0, w1) pairing n=0 with valid witness w1 for n=1

!(import! &self interface)
!(import-as! &self mathematics math)

(= (make-mod $shift-val $read-body $rule-body)
   (module:install (quote (Source
     (Record (: add (Definition (Pi a Nat (Pi b Nat Nat))
       (fn a (fn b (IndG Nat (Params) (fn k Nat)
         (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
         (Indices) a))))))
     (Record (: shift (Definition Nat $shift-val)))
     (Record (: read  (Definition (Pi k Nat Nat) $read-body)))
     (Record (: decide (Definition
       (Pi policy (Pi x Nat Nat)
         (Pi n Nat
           (Pi w (Sigma m Nat (Id Nat m (App (Ref read) n)))
             (Sigma choose (Pi k Nat Nat)
               (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w))))))))
       $rule-body)))))))

!(bind! &rule-v1 (quote (fn policy (Pi x Nat Nat) (fn n Nat (fn w (Sigma m Nat (Id Nat m (App (Ref read) n)))
  (Ann (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))
       (Pair (fn k Nat (App policy (App (App (Ref add) (Ref shift)) (App (App (Ref add) k) (Fst w)))))
             (Refl (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))))))))

!(bind! &rule-v3 (quote (fn policy (Pi x Nat Nat) (fn n Nat (fn w (Sigma m Nat (Id Nat m (App (Ref read) n)))
  (Ann (Sigma choose (Pi k Nat Nat) (Id Nat (App choose zero) (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))
       (Pair (fn k Nat (App policy (App (App (Ref add) (Ref shift)) (App (App (Ref add) (App (App (Ref add) k) k)) (Fst w)))))
             (Refl (App policy (App (App (Ref add) (Ref shift)) (Fst w)))))))))))

!(bind! &v1 (make-mod (quote (succ zero))        (quote (fn k Nat (succ k))) &rule-v1))
!(bind! &v2 (make-mod (quote (succ (succ zero))) (quote (fn k Nat (succ k))) &rule-v1))
!(bind! &v3 (make-mod (quote (succ zero))        (quote (fn k Nat (succ k))) &rule-v3))

!(bind! &head      (quote (Ref decide)))
!(bind! &policy    (quote (fn x Nat (succ (succ x)))))
!(bind! &early     (let $p &policy (quote ($p))))
!(bind! &open-call (let* (($h &head) ($e &early)) (quote (Call $h $e ()))))

(= (mk-w $n $m)
   (quote (Ann (Sigma m Nat (Id Nat m (App (Ref read) $n))) (Pair $m (Refl $m)))))

!(bind! &w0      (mk-w zero (quote (succ zero))))
!(bind! &w1      (mk-w (quote (succ zero)) (quote (succ (succ zero)))))
!(bind! &w2-bare (quote (Pair (succ (succ (succ zero))) (Refl (succ (succ (succ zero)))))))
!(bind! &w0-alt  (quote (Pair (succ zero) (Refl (Fst (Pair (succ zero) zero))))))

!(bind! &late-inputs
   (let* (($a &w0) ($b &w1) ($c &w2-bare) ($d &w0-alt))
     (quote ((zero $a)
             ((succ zero) $b)
             ((succ (succ zero)) $c)
             ((succ zero) $b)
             (zero $d)))))

!(bind! &wrong-cross (let $b &w1 (quote (zero $b))))

(= (call-at ($n $w))
   (let* (($h &head) ($e &early)) (quote (Call $h $e ($n $w)))))

(= (term-at ($n $w))
   (let* (($h &head) ($p &policy)) (quote (App (App (App $h $p) $n) $w))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (observe-term $rev $term)
   (let* (((Judged $_1 $_2 (Typed (Sigma (Pi Nat Nat) (Id Nat (App (idx 0) zero) $rhs))))
           (App $rev (quote (type:infer $term))))
          ((Judged $_3 $_4 (Normal Nat $k0)) (App $rev (quote (type:normal (App (Fst $term) zero)))))
          ((Judged $_5 $_6 (Normal Nat $k1)) (App $rev (quote (type:normal (App (Fst $term) (succ zero))))))
          ((Judged $_7 $_8 (Normal (Id Nat $lhs $rhs2) (Refl $ev))) (App $rev (quote (type:normal (Snd $term))))))
     (Obs $k0 $k1 (and (== $k0 $rhs) (and (== $k0 $lhs) (and (== $k0 $rhs2) (== $k0 $ev)))))))

(= (prefix-out (Prefix $_k $_a (Has $out $_T) $_pr)) $out)

(= (prefix-tag $res)
   (case $res
     (((Prefix $_k $_c $_r $_p) Prefix)
      ((Rejected $why) (Rejected $why))
      ((SourceRefused $_r) SourceRefused)
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

; --- SUMMARY ---
!(let* (($r1 (math:reviewer &v1))
        ($r2 (math:reviewer &v2))
        ($r3 (math:reviewer &v3))
        ($c0 (call-at (car-atom &late-inputs)))
        ($cw (call-at &wrong-cross))
        ($tw (term-at &wrong-cross))
        ((Judged $_w1 $_w2 $w-inf) (App $r1 (quote (type:infer $tw))))
        ($p1  (interface:prefix &v1 $c0 2000000))
        ($c12 (interface:carry-prefix &v1 &v2 $c0 $p1 2000000))
        ($c13 (interface:carry-prefix &v1 &v3 $c0 $p1 2000000))
        ($p3  (interface:prefix &v3 $c0 2000000)))
   (LateWitness
     (NativeV1 (map-atom &late-inputs $l (observe-term $r1 (term-at $l))))
     (NativeV2 (map-atom &late-inputs $l (observe-term $r2 (term-at $l))))
     (NativeV3 (map-atom &late-inputs $l (observe-term $r3 (term-at $l))))
     (WrongCross
       (Infer (verdict $w-inf))
       (Stage (prefix-tag (interface:prefix &v1 $cw 2000000))))
     (PrefixChecks
       (V1 (prefix-tag $p1))
       (CarryV1ToV2 (prefix-tag $c12) (Replayed (== $c12 (interface:replay-prefix &v2 $c0 $c12 2000000)))
                    (Eval (observe-term $r2 (prefix-out $c12))))
       (CarryV1ToV3 (prefix-tag $c13))
       (FreshV3 (prefix-tag $p3) (Eval (observe-term $r3 (prefix-out $p3)))))))
