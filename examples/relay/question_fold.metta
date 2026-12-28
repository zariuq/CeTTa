; Genuine type-level Nat IndG fold whose depth changes the number of questions:
;   Q : Pi n Nat (Pi acc Nat (Sort 0))
;     Q 0 acc       = Sigma total Nat (Id Nat total acc)
;     Q (succ k) acc = Pi x Nat (Q k (add acc x))
;   ask : Pi n Nat (Pi acc Nat (Q n acc))
; Pure closed Nat/Id/Pi/Sigma/IndG syntax (zero Ref/external declarations; eligible for
; Dependent on annotated terms and ExplicitPaths including bare lambdas). Uses computed
; discriminants (projections, beta-redexes, recursive sum) with type:check/spine/normal.

!(bind! &add (quote (fn a Nat (fn b Nat
  (IndG Nat (Params) (fn k Nat)
    (Cases (Case zero b) (Case succ (fn k (fn ih (succ ih)))))
    (Indices) a)))))

!(bind! &Q-type (quote (Pi n Nat (Pi acc Nat (Sort 0)))))
!(bind! &Q (let $a &add (quote (fn n Nat
  (IndG Nat (Params) (fn _ (Pi acc Nat (Sort 0)))
    (Cases
      (Case zero (fn acc Nat (Sigma total Nat (Id Nat total acc))))
      (Case succ (fn k (fn ih (fn acc Nat
        (Pi x Nat (App ih (App (App $a acc) x))))))))
    (Indices) n)))))

!(bind! &ask-type (let $q &Q (quote (Pi n Nat (Pi acc Nat (App (App $q n) acc))))))
!(bind! &ask (let* (($a &add) ($q &Q)) (quote (fn n Nat
  (IndG Nat (Params) (fn k (Pi acc Nat (App (App $q k) acc)))
    (Cases
      (Case zero (fn acc Nat (Pair acc (Refl acc))))
      (Case succ (fn k (fn ih (fn acc Nat
        (fn x Nat (App ih (App (App $a acc) x))))))))
    (Indices) n)))))

; Computed discriminants (projections, beta-redexes, recursive sum):
!(bind! &len0-proj (quote (Fst (Pair zero (succ zero)))))
!(bind! &len1-beta (quote (App (fn k Nat (succ k)) zero)))
!(bind! &len2-proj (quote (Fst (Pair (succ (succ zero)) zero))))
!(bind! &len2-beta (quote (App (fn k Nat (succ k)) (succ zero))))
!(bind! &len3-sum  (let $a &add (quote (App (App $a (succ zero)) (succ (succ zero))))))

; Expected fold types & generic folded inhabitants at depths 0, 1, 2 (proj & beta), 3:
!(bind! &ty0  (let* (($q &Q) ($d &len0-proj)) (quote (App (App $q $d) (succ zero)))))
!(bind! &ty1  (let* (($q &Q) ($d &len1-beta)) (quote (App (App $q $d) zero))))
!(bind! &ty2  (let* (($q &Q) ($d &len2-proj)) (quote (App (App $q $d) zero))))
!(bind! &ty2b (let* (($q &Q) ($d &len2-beta)) (quote (App (App $q $d) (succ zero)))))
!(bind! &ty3  (let* (($q &Q) ($d &len3-sum))  (quote (App (App $q $d) zero))))

!(bind! &head0  (let* (($f &ask) ($d &len0-proj)) (quote (App (App $f $d) (succ zero)))))
!(bind! &head1  (let* (($f &ask) ($d &len1-beta)) (quote (App (App $f $d) zero))))
!(bind! &head2  (let* (($f &ask) ($d &len2-proj)) (quote (App (App $f $d) zero))))
!(bind! &head2b (let* (($f &ask) ($d &len2-beta)) (quote (App (App $f $d) (succ zero)))))
!(bind! &head3  (let* (($f &ask) ($d &len3-sum))  (quote (App (App $f $d) zero))))

; Direct inhabitants (annotated & bare) and operand lists:
!(bind! &direct2      (let $a &add (quote (fn x Nat (fn y Nat (Pair (App (App $a x) y) (Refl (App (App $a x) y))))))))
!(bind! &direct2-bare (let $a &add (quote (fn x (fn y (Pair (App (App $a x) y) (Refl (App (App $a x) y))))))))
!(bind! &direct2-ann  (let* (($t &ty2) ($d &direct2)) (quote (Ann $t $d))))
!(bind! &args0 (quote ()))
!(bind! &args1 (quote ((succ zero))))
!(bind! &args2 (quote ((succ zero) (succ (succ zero)))))
!(bind! &args3 (quote ((succ zero) (succ (succ zero)) (succ (succ (succ zero))))))

; Negative inhabitants: wrong witness, changed lengths (too short/long/zero), wrong domain:
!(bind! &bad-witness (let $a &add (quote (fn x Nat (fn y Nat
  (Pair (succ (App (App $a x) y)) (Refl (succ (App (App $a x) y)))))))))
!(bind! &bad-short   (quote (fn x Nat (Pair x (Refl x)))))
!(bind! &bad-zero    (quote (Pair zero (Refl zero))))
!(bind! &bad-domain  (quote (fn x (Id Nat zero zero) (fn y Nat (Pair y (Refl y))))))

(= (apply-args $head $args) (foldl-atom $args $head $acc $x (quote (App $acc $x))))

(= (verdict $res)
   (case $res
     (((Checked $_t) Checked)
      ((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (check-term $t $T) (verdict (type:check $t $T)))

(= (spine-shape $head $args)
   (let (Spine $path $_out $stop) (type:spine $head $args)
     (Shape (map-atom $path $s (car-atom $s))
            (case $stop (((Rejected $why $_d) (Rejected $why)) ($other $other))))))

(= (eval-fold $head $args)
   (let* (($term (apply-args $head $args))
          ((Spine $path $_out Done) (type:spine $head $args))
          ((Normal (Sigma Nat (Id Nat (idx 0) $rhs)) (Pair $val (Refl $ev))) (type:normal $term)))
     (FoldObs (Opened (size-atom $path)) (Normal $val)
              (Consistent (and (== $val $rhs) (== $val $ev))))))

; --- SUMMARY ---
!(QuestionFold
   (Definitions
     (Q          (check-term &Q &Q-type))
     (Ask        (check-term &ask &ask-type))
     (Direct2    (check-term &direct2 &ty2))
     (Direct2Bar (check-term &direct2-bare &ty2)))
   (Folds
     (Len0Proj (eval-fold &head0  &args0))
     (Len1Beta (eval-fold &head1  &args1))
     (Len2Proj (eval-fold &head2  &args2))
     (Len2Beta (eval-fold &head2b &args2))
     (Len3Sum  (eval-fold &head3  &args3)))
   (Spines
     (Len0Extra    (spine-shape &head0 &args1))
     (Len2Partial  (spine-shape &head2 &args1))
     (Len2Extra    (spine-shape &head2 &args3))
     (Len3Exact    (spine-shape &head3 &args3))
     (Direct2Exact (spine-shape &direct2-ann &args2))
     (BadArgType   (spine-shape &head2 (quote ((Refl zero) zero)))))
   (RejectedChecks
     (WrongWitness  (check-term &bad-witness &ty2))
     (TooShort      (check-term &bad-short &ty2))
     (TooLong       (check-term &direct2 &ty1))
     (ZeroForOne    (check-term &bad-zero &ty1))
     (WrongDomain   (check-term &bad-domain &ty2))
     (PartialNotSig (check-term (apply-args &head2 &args1)
                                (quote (Sigma total Nat (Id Nat total (succ zero))))))))
