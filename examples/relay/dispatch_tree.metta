; Native dependent client for prepared constructor evaluation over a 4-constructor
; parameterized, depth-indexed dispatch tree with a function-valued recursive field:
;   - Family: DTree : Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
;     - leaf  : depth 0 payload A
;     - shift : depth d -> succ d unary recursive child
;     - fan   : depth d -> succ d function-valued recursive child (Pi k Nat (DTree A d))
;     - join  : depth d -> succ d binary recursive children
; Exposed bindings:
;   - &m        : frozen mathematics module (DTree + opaque-sub)
;   - &rev      : reusable reviewer bound to frozen module &m
;   - &head     : fixed closed IndG head (Params, motive, Cases, Indices 2; no subject)
;   - &subjects : 8 distinct subjects at index 2 covering 3 enabled constructors
;                 (shift, fan, join), concrete trees, and neutral Opaque children
;   - &wrong    : valid DTree Nat 1 subject rejected at index 2
;   - &one-step : manual symbolic one-step fan iota equality checked via type:check

!(import! &self principle)
!(import-as! &self mathematics math)

(: DTree (Inductive 1 (Pi A (Sort 0) (Pi d Nat (Sort 0)))
  (Constructors
    (leaf  (Pi A (Sort 0) (Pi val A (DTree A zero))))
    (shift (Pi A (Sort 0) (Pi d Nat (Pi child (DTree A d) (DTree A (succ d))))))
    (fan   (Pi A (Sort 0) (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree A d)) (DTree A (succ d)))))))
    (join  (Pi A (Sort 0) (Pi d Nat (Pi left (DTree A d) (Pi right (DTree A d) (DTree A (succ d))))))))))

(: opaque-sub (Opaque (DTree Nat (succ zero)) (shift Nat zero (leaf Nat zero))))

!(bind! &m (math:freeze))
!(bind! &rev (math:reviewer &m))

!(bind! &head (quote
  (IndG DTree (Params Nat) (fn k (fn t Nat))
    (Cases
      (Case leaf  (fn v v))
      (Case shift (fn k (fn ch (fn ih (succ ih)))))
      (Case fan   (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
      (Case join  (fn k (fn l (fn r (fn ihl (fn ihr
        (IndG Nat (Params) (fn j Nat)
          (Cases (Case zero ihr) (Case succ (fn j (fn acc (succ acc)))))
          (Indices) ihl))))))))
    (Indices (succ (succ zero))))))

!(bind! &subjects (quote (
  (shift Nat (succ zero) (shift Nat zero (leaf Nat (succ zero))))
  (fan Nat (succ zero) (succ zero) (fn k Nat (fan Nat zero k (fn m Nat (leaf Nat m)))))
  (join Nat (succ zero) (shift Nat zero (leaf Nat (succ zero))) (fan Nat zero (succ zero) (fn k Nat (leaf Nat (succ k)))))
  (fan Nat (succ zero) (succ (succ zero)) (fn k Nat (shift Nat zero (leaf Nat (succ (succ k))))))
  (shift Nat (succ zero) (Ref opaque-sub))
  (fan Nat (succ zero) (succ zero) (fn k Nat (Ref opaque-sub)))
  (join Nat (succ zero) (shift Nat zero (leaf Nat (succ (succ zero)))) (Ref opaque-sub))
  (join Nat (succ zero) (Ref opaque-sub) (shift Nat zero (leaf Nat (succ zero))))
)))

!(bind! &wrong (quote (shift Nat zero (leaf Nat (succ zero)))))

!(bind! &one-step (quote (Has
  (fn d Nat (fn probe Nat (fn next (Pi k Nat (DTree Nat d))
    (Refl (succ (succ (IndG DTree (Params Nat) (fn k (fn t Nat))
      (Cases
        (Case leaf  (fn v v))
        (Case shift (fn k (fn ch (fn ih (succ ih)))))
        (Case fan   (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
        (Case join  (fn k (fn l (fn r (fn ihl (fn ihr
          (IndG Nat (Params) (fn j Nat)
            (Cases (Case zero ihr) (Case succ (fn j (fn acc (succ acc)))))
            (Indices) ihl))))))))
      (Indices d) (App next probe))))))))
  (Pi d Nat (Pi probe Nat (Pi next (Pi k Nat (DTree Nat d))
    (Id Nat
      (IndG DTree (Params Nat) (fn k (fn t Nat))
        (Cases
          (Case leaf  (fn v v))
          (Case shift (fn k (fn ch (fn ih (succ ih)))))
          (Case fan   (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
          (Case join  (fn k (fn l (fn r (fn ihl (fn ihr
            (IndG Nat (Params) (fn j Nat)
              (Cases (Case zero ihr) (Case succ (fn j (fn acc (succ acc)))))
              (Indices) ihl))))))))
        (Indices (succ d)) (fan Nat d probe next))
      (succ (succ (IndG DTree (Params Nat) (fn k (fn t Nat))
        (Cases
          (Case leaf  (fn v v))
          (Case shift (fn k (fn ch (fn ih (succ ih)))))
          (Case fan   (fn k (fn pr (fn nx (fn ih (succ (succ (App ih pr))))))))
          (Case join  (fn k (fn l (fn r (fn ihl (fn ihr
            (IndG Nat (Params) (fn j Nat)
              (Cases (Case zero ihr) (Case succ (fn j (fn acc (succ acc)))))
              (Indices) ihl))))))))
        (Indices d) (App next probe)))))))))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (apply-head $h $s)
   (let ($op $fam $params $motive $cases $idx) $h
     (quote ($op $fam $params $motive $cases $idx $s))))

(= (norm-at $s)
   (let* (($expr (apply-head &head $s))
          ((Judged $_k $_g $r) (&rev (quote (type:normal $expr)))))
     (case $r (((Normal Nat $v) (Ok $v)) ($o (verdict $o))))))

; --- SUMMARY ---
!(let* (((Judged $_ik $_ig $ind-r) (&rev (quote (type:induction DTree))))
        ((Equations $_T $rules) (principle:equations &m DTree 0 Declared))
        ((Has $os-t $os-T) &one-step)
        ((Judged $_ok $_og $os-r) (&rev (quote (type:check $os-t $os-T)))))
   (FamilyChecks
     (InductionHead (verdict $ind-r))
     (Equations (map-atom $rules (Law $label $_n $_rule $claim)
       (let (Judged $_k $_g $r) (&rev $claim) ($label (verdict $r)))))
     (OneStepFan (verdict $os-r))))

!(SubjectNormals (map-atom &subjects $s (norm-at $s)))

!(WrongIndex (norm-at &wrong))
