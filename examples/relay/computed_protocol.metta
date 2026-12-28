; Computed dependent instrument protocol (works independently of interface:prepare-prefix):
;   invoke : Pi scale (Pi x Nat Nat).
;            Pi proto (Pi f (Pi x Nat Nat) (Pi k Nat (Sort 0))).
;            Pi tag   Nat.
;            Pi body  (Pi f (Pi x Nat Nat) (App (App proto f) tag)).
;              (App (App proto scale) tag)
; A late family parameter (`proto` = transparent Ref `ChannelProto` via IndG Nat, or late
; lambda `&lam-proto`) computes a dependent function type expecting a witness `w` for `tag`:
;   - ChannelProto at zero     -> Pi w : Sigma m Nat (Id Nat m (spec zero)). Sigma out ...
;   - ChannelProto at (succ k) -> Pi w : Sigma m Nat (Id Nat m (spec (succ k))). Pi boost : (Nat->Nat). Sigma out ...
;   - &lam-proto   at t        -> Pi w : Sigma m Nat (Id Nat m (spec t)). Sigma out ...
; Exposed integration layout:
;   - &v1 (spec k = k+1, bias = 1), &v2 (spec k = k+2, bias = 1; accepted witness shifts!)
;   - &head = (Ref invoke), &scale = (fn x Nat (succ (succ x))), &early = (&scale),
;     &open-call = (Call (Ref invoke) (&scale) ())
;   - Late input lists: &late-v1 (5 valid), &late-v2 (4 valid),
;     &bad-v1-cross, &bad-v2-cross, &bad-unrelated-bare, &bad-unrelated-refl,
;     &bad-wrong-index-ann, &bad-wrong-dom-nat, &bad-wrong-dom-idx,
;     &bad-wrong-boost-dom, &bad-boost-proof, &bad-lam-unrelated, &bad-lam-dom-idx, &bad-proto-dom

!(import-as! &self mathematics math)

(= (make-mod $spec-body $bias-val)
   (module:install (quote (Source
     (Record (: add (Definition (Pi a Nat (Pi b Nat Nat))
       (fn a (fn b (IndG Nat (Params) (fn k Nat)
         (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
         (Indices) a))))))
     (Record (: bias (Definition Nat $bias-val)))
     (Record (: spec (Definition (Pi k Nat Nat) $spec-body)))
     (Record (: ChannelProto (Definition (Pi f (Pi x Nat Nat) (Pi tag Nat (Sort 0)))
       (fn f (Pi x Nat Nat) (fn tag Nat
         (IndG Nat (Params) (fn _ (Sort 0))
           (Cases
             (Case zero
               (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) zero)))
                 (Sigma out Nat (Id Nat out (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))
             (Case succ (fn k (fn _ih
               (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) (succ k))))
                 (Pi boost (Pi y Nat Nat)
                   (Sigma out Nat (Id Nat out (App boost (App f (App (App (Ref add) (Ref bias)) (Fst w))))))))))))
           (Indices) tag))))))
     (Record (: invoke (Definition
       (Pi scale (Pi x Nat Nat)
         (Pi proto (Pi f (Pi x Nat Nat) (Pi k Nat (Sort 0)))
           (Pi tag Nat
             (Pi body (Pi f (Pi x Nat Nat) (App (App proto f) tag))
               (App (App proto scale) tag)))))
       (fn scale (Pi x Nat Nat)
         (fn proto (Pi f (Pi x Nat Nat) (Pi k Nat (Sort 0)))
           (fn tag Nat
             (fn body (Pi f (Pi x Nat Nat) (App (App proto f) tag))
               (App body scale))))))))))))

!(bind! &v1 (make-mod (quote (fn k Nat (succ k)))        (quote (succ zero))))
!(bind! &v2 (make-mod (quote (fn k Nat (succ (succ k)))) (quote (succ zero))))

!(bind! &head      (quote (Ref invoke)))
!(bind! &scale     (quote (fn x Nat (succ (succ x)))))
!(bind! &early     (let $s &scale (quote ($s))))
!(bind! &open-call (let* (($h &head) ($e &early)) (quote (Call $h $e ()))))
!(bind! &boost     (quote (fn y Nat (succ (succ (succ y))))))

!(bind! &lam-proto (quote (fn f (Pi x Nat Nat) (fn t Nat
  (Pi w (Sigma m Nat (Id Nat m (App (Ref spec) t)))
    (Sigma out Nat (Id Nat out (App f (App (App (Ref add) (Ref bias)) (Fst w))))))))))

!(bind! &body0 (quote (fn f (Pi x Nat Nat)
  (fn w (Sigma m Nat (Id Nat m (App (Ref spec) zero)))
    (Pair (App f (App (App (Ref add) (Ref bias)) (Fst w)))
          (Refl (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))))

!(bind! &body1-lam (quote (fn f (Pi x Nat Nat)
  (fn w (Sigma m Nat (Id Nat m (App (Ref spec) (succ zero))))
    (Pair (App f (App (App (Ref add) (Ref bias)) (Fst w)))
          (Refl (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))))

!(bind! &body1-ref (quote (fn f (Pi x Nat Nat)
  (fn w (Sigma m Nat (Id Nat m (App (Ref spec) (succ zero))))
    (fn boost (Pi y Nat Nat)
      (Pair (App boost (App f (App (App (Ref add) (Ref bias)) (Fst w))))
            (Refl (App boost (App f (App (App (Ref add) (Ref bias)) (Fst w)))))))))))

!(bind! &w1      (quote (Pair (succ zero) (Refl (succ zero)))))
!(bind! &w1-conv (quote (Pair (succ zero) (Refl (Fst (Pair (succ zero) zero))))))
!(bind! &w2      (quote (Pair (succ (succ zero)) (Refl (succ (succ zero))))))
!(bind! &w3      (quote (Pair (succ (succ (succ zero))) (Refl (succ (succ (succ zero)))))))

!(bind! &late-v1
   (let* (($lp &lam-proto) ($b0 &body0) ($b1r &body1-ref) ($b1l &body1-lam)
          ($w1 &w1) ($w1c &w1-conv) ($w2 &w2) ($bo &boost))
     (quote (((Ref ChannelProto) zero $b0 $w1)
             ((Ref ChannelProto) zero $b0 $w1c)
             ((Ref ChannelProto) (succ zero) $b1r $w2 $bo)
             ($lp zero $b0 $w1)
             ($lp (succ zero) $b1l $w2)))))

!(bind! &late-v2
   (let* (($lp &lam-proto) ($b0 &body0) ($b1r &body1-ref) ($b1l &body1-lam)
          ($w2 &w2) ($w3 &w3) ($bo &boost))
     (quote (((Ref ChannelProto) zero $b0 $w2)
             ((Ref ChannelProto) (succ zero) $b1r $w3 $bo)
             ($lp zero $b0 $w2)
             ($lp (succ zero) $b1l $w3)))))

!(bind! &bad-v1-cross (let* (($b0 &body0) ($w2 &w2)) (quote ((Ref ChannelProto) zero $b0 $w2))))
!(bind! &bad-v2-cross (let* (($b0 &body0) ($w1 &w1)) (quote ((Ref ChannelProto) zero $b0 $w1))))
!(bind! &bad-unrelated-bare (let $b0 &body0 (quote ((Ref ChannelProto) zero $b0 (Pair zero (Refl zero))))))
!(bind! &bad-unrelated-refl (let $b0 &body0 (quote ((Ref ChannelProto) zero $b0 (Refl (succ zero))))))
!(bind! &bad-wrong-index-ann
   (let $b0 &body0
     (quote ((Ref ChannelProto) zero $b0
             (Ann (Sigma m Nat (Id Nat m (App (Ref spec) (succ zero))))
                  (Pair (succ (succ zero)) (Refl (succ (succ zero)))))))))
!(bind! &bad-wrong-dom-nat
   (let $w1 &w1
     (quote ((Ref ChannelProto) zero
             (fn f (Pi x Nat Nat) (fn w Nat (Pair (App f w) (Refl (App f w))))) $w1))))
!(bind! &bad-wrong-dom-idx
   (let* (($b1l &body1-lam) ($w1 &w1))
     (quote ((Ref ChannelProto) zero $b1l $w1))))
!(bind! &bad-wrong-boost-dom
   (let* (($b1r &body1-ref) ($w2 &w2))
     (quote ((Ref ChannelProto) (succ zero) $b1r $w2 (fn y (Id Nat zero zero) zero)))))
!(bind! &bad-boost-proof
   (let* (($b1r &body1-ref) ($w2 &w2))
     (quote ((Ref ChannelProto) (succ zero) $b1r $w2 (Refl zero)))))
!(bind! &bad-lam-unrelated
   (let* (($lp &lam-proto) ($b0 &body0))
     (quote ($lp zero $b0 (Pair zero (Refl zero))))))
!(bind! &bad-lam-dom-idx
   (let* (($lp &lam-proto) ($b1l &body1-lam) ($w1 &w1))
     (quote ($lp zero $b1l $w1))))
!(bind! &bad-proto-dom
   (let* (($b0 &body0) ($w1 &w1))
     (quote ((fn f Nat (fn t Nat Nat)) zero $b0 $w1))))

(= (apply-late $args)
   (let $base (let* (($h &head) ($s &scale)) (quote (App $h $s)))
     (foldl-atom $args $base $acc $arg (quote (App $acc $arg)))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (observe-app $rev $term)
   (let* (((Judged $k1 $_2 (Typed (Sigma Nat (Id Nat (idx 0) $ty-rhs))))
           (App $rev (quote (type:infer $term))))
          ((Judged $k2 $_4 (Normal (Sigma Nat (Id Nat (idx 0) $nm-rhs)) (Pair $val (Refl $ev))))
           (App $rev (quote (type:normal $term))))
          ($nv (Pair $val (Refl $ev))))
     (Obs (Written (car-atom $term)) (Normal $val)
          (Checked (and (== $k1 $k2)
                   (and (not (== $term $nv))
                   (and (== $val $ty-rhs) (and (== $val $nm-rhs) (== $val $ev)))))))))

(= (infer-verdict $rev $args)
   (let* (($t (apply-late $args))
          ((Judged $_1 $_2 $res) (App $rev (quote (type:infer $t)))))
     (verdict $res)))

; --- SUMMARY ---
!(let* (($r1 (math:reviewer &v1))
        ($r2 (math:reviewer &v2)))
   (ComputedProtocol
     (V1Accepted (map-atom &late-v1 $a (observe-app $r1 (apply-late $a))))
     (V2Accepted (map-atom &late-v2 $a (observe-app $r2 (apply-late $a))))
     (VersionShift
       (V2InputInV1 (infer-verdict $r1 &bad-v1-cross))
       (V1InputInV2 (infer-verdict $r2 &bad-v2-cross)))
     (NegativeControls
       (UnrelatedBare   (infer-verdict $r1 &bad-unrelated-bare))
       (UnrelatedRefl   (infer-verdict $r1 &bad-unrelated-refl))
       (WrongIndexAnn   (infer-verdict $r1 &bad-wrong-index-ann))
       (WrongDomNat     (infer-verdict $r1 &bad-wrong-dom-nat))
       (WrongDomIdx     (infer-verdict $r1 &bad-wrong-dom-idx))
       (WrongBoostDom   (infer-verdict $r1 &bad-wrong-boost-dom))
       (BoostProof      (infer-verdict $r1 &bad-boost-proof))
       (LamUnrelated    (infer-verdict $r1 &bad-lam-unrelated))
       (LamDomIdx       (infer-verdict $r1 &bad-lam-dom-idx))
       (ProtoDom        (infer-verdict $r1 &bad-proto-dom)))))
