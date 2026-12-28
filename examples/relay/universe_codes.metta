; The family B x depends on two earlier binders. Apply the
; decoded section at Nat and the family of paths from n to n.
!(import! &self level)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))
!(bind! &bounds (quote (Levels 0 0 0)))
!(bind! &family (quote
  (Product (Universe 0) (fn A
    (Product (Product (Parameter 0 A) (fn x (Universe 0))) (fn B
      (Product (Parameter 0 A) (fn x
        (Product (Parameter 0 (App B x)) (fn y
          (Identity (Parameter 0 (App B x)) y y)))))))))))
!(bind! &proof (quote (fn X (fn F (fn n (fn p (Refl p)))))))
!(level:check &m &family &proof &bounds)
!(car-atom (level:check &m &family (quote (fn X (fn F (fn n (fn p (Refl n)))))) &bounds))
!(let* (($witness &proof)
        ((Decoded $code (Has $type $sort)) (level:decode &m &family &bounds))
        ($closed (quote (Ann $type $witness)))
        ($call (quote (App (App (App (App $closed Nat) (fn n (Id Nat n n))) zero) (Refl zero)))))
    (AtZero $sort (run $call) (module:query &m $call)))

; Two paths through the universes give one type and distinct codes.
!(let* (((Decoded $a (Has $x $u)) (level:decode &m (quote (Lift 1 4 (Universe 0))) &bounds))
        ((Decoded $b (Has $y $v)) (level:decode &m (quote (Lift 2 4 (Lift 1 2 (Universe 0)))) &bounds)))
    (Routes (== $a $b) (== $x $y) $u $v))
!(level:decode &m (quote (Lift 2 4 (Universe 0))) &bounds)
!(level:decode &m (quote (Lift 1 0 (Universe 0))) &bounds)

; A parameter must belong to its declared sort. A binder is not
; itself a code. Membership is a separate question after decoding.
!(level:decode &m (quote (Parameter 0 (Sort 0))) &bounds)
!(level:decode &m (quote (Product (Universe 0) (fn x x))) &bounds)
!(bind! &pair (quote (Sum (Parameter 0 Nat) (fn n (Identity (Parameter 0 Nat) n zero)))))
!(level:check &m &pair (quote (Pair zero (Refl zero))) &bounds)
!(car-atom (level:check &m &pair (quote (Pair (succ zero) (Refl zero))) &bounds))

; Pull back one binder at a time. Compare the resulting fibre with
; the type obtained by applying the original section in one call.
!(let* (($witness &proof) ($B (quote (fn n (Id Nat n n))))
        ((Decoded $code (Has $section $rank)) (level:decode &m &family &bounds))
        ((Decoded $a $first) (level:at &m &family Nat &bounds))
        ((Decoded $b $second) (level:at &m $a $B &bounds))
        ((Decoded $x $third) (level:at &m $b zero &bounds))
        ((Decoded $y (Has $fibre $universe)) (level:at &m $x (quote (Refl zero)) &bounds))
        ($call (quote (App (App (App (App (Ann $section $witness) Nat) $B) zero) (Refl zero))))
        ((Judged $id $ask (Normal $actual $value))
          (math:review &m (quote (type:normal $call))))
        ((Judged $key $q $comparison)
          (math:review &m (quote (type:equal $universe $fibre $actual (Levels 0 0 0))))))
   (Fibre $comparison (level:check &m $y $value &bounds)
      (car-atom (level:at &m $x (quote (Refl (succ zero))) &bounds))))
!(level:check &m (quote (Universe 3)) (quote (Sort 2)) &bounds)
!(level:check &m (quote (Universe 2)) (quote (Sort 2)) &bounds)
!(level:at &m (quote (Product (Parameter 0 Nat) (fn n (Parameter 0 Nat)))) Nat &bounds)

; The same code family can select different fibres by induction.
(: Side (Inductive 0 (Sort 0) (Constructors (left Side) (right Side))))
(: payload (Definition (Pi s Side (Sort 0))
   (fn s (IndG Side (Params) (fn i (Sort 0))
      (Cases (Case left Nat) (Case right (Id Nat zero zero))) (Indices) s))))
!(bind! &side (math:freeze))
!(bind! &one (quote (Levels 1 0 0)))
!(bind! &row (quote (Sum (Parameter 0 Side) (fn s (Parameter 0 (Ref payload s))))))
!(car-atom (level:decode &side &row &bounds))
!(level:check &side &row (quote (Pair left zero)) &one)
!(level:check &side &row (quote (Pair right (Refl zero))) &one)
!(car-atom (level:check &side &row (quote (Pair right zero)) &one))
!(let (Decoded $c $judgment) (level:at &side &row right &one)
   (level:check &side $c (quote (Refl zero)) &one))
