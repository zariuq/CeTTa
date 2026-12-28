; Mixed computational and type-only transparent definitions in one theorem:
;   - bias, shift: transparent Definitions unfolded computationally to reduce
;     (Ref shift n) = (succ n) on open n : Nat.
;   - policy: transparent Definition genuinely used in the statement as an
;     argument to an abstract higher-order function eval, but only by type.
; Two module revisions test revision stability:
;   - &rev-type-only changes only policy's body (statement preserved; concrete
;     evaluation at eval = fn idx (fn h (App h idx)) shifts from 1 to 2).
;   - &rev-compute changes bias's body (computational premise broken).

!(import! &self interface)
!(import-as! &self mathematics math)

(= (make-mod $bias-body $policy-body)
   (module:install (quote (Source
     (Record (: bias (Definition Nat $bias-body)))
     (Record (: shift (Definition (Pi n Nat Nat)
       (fn n (IndG Nat (Params) (fn k Nat)
         (Cases (Case zero n) (Case succ (fn k (fn ih (succ ih)))))
         (Indices) (Ref bias))))))
     (Record (: policy (Definition (Pi k Nat Nat) $policy-body)))))))

!(bind! &v1 (make-mod (succ zero) (fn k k)))
!(bind! &rev-type-only (make-mod (succ zero) (fn k (succ k))))
!(bind! &rev-compute (make-mod (succ (succ zero)) (fn k k)))

!(bind! &theorem (quote (Has
  (fn n Nat (fn eval (Pi idx Nat (Pi h (Pi k Nat Nat) Nat))
    (Refl (App (App eval (succ n)) (Ref policy)))))
  (Pi n Nat (Pi eval (Pi idx Nat (Pi h (Pi k Nat Nat) Nat))
    (Id Nat
      (App (App eval (Ref shift n)) (Ref policy))
      (App (App eval (succ n)) (Ref policy))))))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (slot-kind $mode) (if (== (get-metatype $mode) Expression) (car-atom $mode) $mode))

(= (check-in $mod)
   (let* (((Has $t $T) &theorem)
          ((Judged $_k $_g $r) (math:review $mod (quote (type:check $t $T)))))
     (verdict $r)))

(= (eval-in $mod)
   (let* (((Has $t $T) &theorem)
          ($q (quote (type:normal (App (App (Ann $T $t) zero)
                (fn idx Nat (fn h (Pi k Nat Nat) (App h idx)))))))
          ((Judged $_k $_g (Normal $_ty $val)) (math:review $mod $q)))
     $val))

(= (summarize-route $mod $route)
   (case $route
     (((Translation $_k $slots $_src $dst $_art)
       (Ok (== &theorem $dst)
           (== $route (interface:replay $mod &theorem $route 3000000))
           (map-atom $slots (Slot $label $mode $_t) ($label (slot-kind $mode)))))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (summarize-carry $origin $target $res)
   (let (Translation $ok $_osl $_os $_od $oa) $origin
     (case $res
       (((Translation $k $_slots $_src $dst $art)
         (Carried (not (== $ok $k)) (== $oa $art) (== &theorem $dst)
                  (== $res (interface:replay $target &theorem $res 3000000))))
        ((SourceRefused $_why) SourceRefused)
        ($other $other)))))

; --- SUMMARY ---
!(NativeChecks
   (V1 (check-in &v1))
   (RevTypeOnly (check-in &rev-type-only))
   (RevCompute (check-in &rev-compute))
   (EvalV1 (eval-in &v1))
   (EvalRevTypeOnly (eval-in &rev-type-only)))

!(bind! &tr-v1 (interface:translate-one &v1 &theorem 3000000))
!(bind! &tr-type (interface:translate-one &rev-type-only &theorem 3000000))
!(bind! &tr-comp (interface:translate-one &rev-compute &theorem 3000000))

!(TranslationChecks
   (V1 (summarize-route &v1 &tr-v1))
   (RevTypeOnly (summarize-route &rev-type-only &tr-type))
   (RevCompute (summarize-route &rev-compute &tr-comp)))

!(CarryChecks
   (CarryTypeOnly (summarize-carry &tr-v1 &rev-type-only (interface:carry &v1 &rev-type-only &theorem &tr-v1 3000000)))
   (CarryCompute (summarize-carry &tr-v1 &rev-compute (interface:carry &v1 &rev-compute &theorem &tr-v1 3000000))))
