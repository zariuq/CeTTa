; Indexed, universe-cumulative dependent telescope across two universe levels:
;   T(u) := Pi f : (Nat -> Sort 0).
;             Sigma A  : Sort u.
;             Sigma eq : Id (Sort u) A (f zero).
;             Pi x : A. Id A x x
; Highlights:
;   - Both eq and (Pi x : A. Id A x x) depend on the earlier slot A (and f).
;   - &bare (bare lambdas + dependent pair) is non-synthesizing (Residual domain-required),
;     yet checks at both &T0 (level 0) and &T1 (level 1).
;   - &value (annotated lambdas + dependent pair) synthesizes only a non-dependent
;     Sigma, checks at both &T0 and &T1, and belongs to authored theory Dependent.
;   - Outer (Ann &T0 ...) unlocks dependent projections (Fst (Snd ...)) and (Snd (Snd ...)),
;     which lift cumulatively from Sort 0 to Sort 1.
;   - Illuminating rejections: downhill Sort 1 -> Sort 0, Pi domain invariance in BOTH
;     directions (covariant upward shift AND contravariant downward shift, even though
;     (Nat -> Sort 0) <: (Nat -> Sort 1) and Sort 0 <: Sort 1), and dependent slot mismatch.

!(import! &self theory)

(= (pack-type $u)
   (quote (Pi f (Pi k Nat (Sort 0))
            (Sigma A (Sort $u)
              (Sigma eq (Id (Sort $u) A (App f zero))
                (Pi x A (Id A x x)))))))

!(bind! &T0 (pack-type 0))
!(bind! &T1 (pack-type 1))
!(bind! &T-wide-dom (quote (Pi f (Pi k Nat (Sort 1))
                             (Sigma A (Sort 1)
                               (Sigma eq (Id (Sort 1) A (App f zero))
                                 (Pi x A (Id A x x)))))))
!(bind! &fam (quote (fn k Nat (Id Nat k k))))

!(bind! &bare       (quote (fn f (Pair (App f zero) (Pair (Refl (App f zero)) (fn x (Refl x)))))))
!(bind! &value      (quote (fn f (Pi k Nat (Sort 0))
                             (Pair (App f zero) (Pair (Refl (App f zero)) (fn x (App f zero) (Refl x)))))))
!(bind! &value-wide (quote (fn f (Pi k Nat (Sort 1))
                             (Pair (App f zero) (Pair (Refl (App f zero)) (fn x (App f zero) (Refl x)))))))
!(bind! &bad-slot   (quote (fn f (Pi k Nat (Sort 0))
                             (Pair (App f zero) (Pair (Refl (App f (succ zero))) (fn x (App f zero) (Refl x)))))))

!(bind! &ann0      (let* (($t &T0)         ($v &value))      (quote (Ann $t $v))))
!(bind! &ann1      (let* (($t &T1)         ($v &value))      (quote (Ann $t $v))))
!(bind! &ann0-bare (let* (($t &T0)         ($v &bare))       (quote (Ann $t $v))))
!(bind! &ann-wide  (let* (($t &T-wide-dom) ($v &value-wide)) (quote (Ann $t $v))))

!(bind! &app0      (let* (($a &ann0)      ($f &fam)) (quote (App $a $f))))
!(bind! &app1      (let* (($a &ann1)      ($f &fam)) (quote (App $a $f))))
!(bind! &app0-bare (let* (($a &ann0-bare) ($f &fam)) (quote (App $a $f))))

!(bind! &fst0      (let $p &app0      (quote (Fst $p))))
!(bind! &eqp0      (let $p &app0      (quote (Fst (Snd $p)))))
!(bind! &eqp1      (let $p &app1      (quote (Fst (Snd $p)))))
!(bind! &eqp0-bare (let $p &app0-bare (quote (Fst (Snd $p)))))
!(bind! &self0     (let $p &app0      (quote (Snd (Snd $p)))))
!(bind! &self0-at  (let $s &self0     (quote (App $s (Refl zero)))))

!(bind! &contra-tm (quote (Ann (Pi T (Sort 1) Nat) (fn T (Sort 1) zero))))
!(bind! &contra-ty (quote (Pi T (Sort 0) Nat)))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

; --- SUMMARY ---
!(let* (($t0 &T0) ($t1 &T1) ($tw &T-wide-dom) ($f &fam)
        ($vb &bare) ($vl &value) ($vbad &bad-slot)
        ($a0 &ann0) ($a1 &ann1) ($a0b &ann0-bare) ($aw &ann-wide)
        ($p0 &app0) ($p1 &app1) ($p0b &app0-bare)
        ($f0 &fst0) ($e0 &eqp0) ($e1 &eqp1) ($e0b &eqp0-bare) ($s0 &self0) ($sa &self0-at)
        ($ctm &contra-tm) ($cty &contra-ty)
        ($eq0-ty   (quote (Id (Sort 0) $f0 (App $f zero))))
        ($eq1-ty   (quote (Id (Sort 1) $f0 (App $f zero))))
        ($eq1b-ty  (quote (Id (Sort 1) (Fst $p0b) (App $f zero))))
        ($eq0-down (quote (Id (Sort 0) (Fst $p1) (App $f zero))))
        ($self0-ty (quote (Pi x $f0 (Id $f0 x x))))
        ($sa-ty    (quote (Id (Id Nat zero zero) (Refl zero) (Refl zero)))))
   (LevelReadings
     (Synthesis
       (Bare     (verdict (type:infer $vb)))
       (Value    (verdict (type:infer $vl)))
       (Ann0Bare (verdict (type:infer $a0b)))
       (Ann0     (verdict (type:infer $a0))))
     (TwoLevels
       (Bare0     (verdict (type:check $vb $t0)))
       (Bare1     (verdict (type:check $vb $t1)))
       (Value0    (verdict (type:check $vl $t0)))
       (Value1    (verdict (type:check $vl $t1)))
       (LiftBare  (verdict (type:check $a0b $t1)))
       (LiftValue (verdict (type:check $a0 $t1))))
     (Projections
       (Fst0      (type:normal $f0))
       (Eqp0At0   (verdict (type:check $e0 $eq0-ty)))
       (Eqp0At1   (verdict (type:check $e0 $eq1-ty)))
       (Eqp0Bare1 (verdict (type:check $e0b $eq1b-ty)))
       (Eqp0Norm  (type:normal $e0))
       (Self0At   (type:normal $sa)))
     (Rejections
       (DownAnn1To0  (verdict (type:check $a1 $t0)))
       (DownEqp1To0  (verdict (type:check $e1 $eq0-down)))
       (DomainUp     (verdict (type:check $a0 $tw)))
       (DomainContra (verdict (type:check $aw $t1)))
       (PiContra     (verdict (type:check $ctm $cty)))
       (WrongSlot    (verdict (type:check $vbad $t0))))
     (AuthoredDependent
       (Val0         (theory:check Dependent (quote (checks $vl $t0)) 120000))
       (Val1         (theory:check Dependent (quote (checks $vl $t1)) 120000))
       (LiftValue    (theory:check Dependent (quote (checks $a0 $t1)) 120000))
       (Eqp0At1      (theory:check Dependent (quote (checks $e0 $eq1-ty)) 120000))
       (HasSelf0     (theory:check Dependent (quote (has $s0 $self0-ty)) 120000))
       (DownAnn1To0  (theory:check Dependent (quote (checks $a1 $t0)) 120000))
       (DownEqp1To0  (theory:check Dependent (quote (checks $e1 $eq0-down)) 120000))
       (DomainUp     (theory:check Dependent (quote (checks $a0 $tw)) 120000))
       (DomainContra (theory:check Dependent (quote (checks $aw $t1)) 120000))
       (PiContra     (theory:check Dependent (quote (checks $ctm $cty)) 120000))
       (WrongSlot    (theory:check Dependent (quote (checks $vbad $t0)) 120000))
       (BareOutside  (theory:check Dependent (quote (checks $vb $t0)) 120000))
       (SelfAtBound  (theory:check Dependent (quote (checks $sa $sa-ty)) 120000)))))
