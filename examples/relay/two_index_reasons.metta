; Genuinely indexed higher-order fold whose same first step has two distinct,
; minimal checked sufficient sets of definition bodies:
;   - Family: Gauge : Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
;     - seed : payload A at arbitrary index n
;     - step : recursive child advancing n -> succ n
;     - fork : higher-order child (Pi k Nat (Gauge A n)) advancing n -> succ n
;   - In &start (left=0, right=0, f=const 1):
;     * Subject has index (succ (Ref f (Ref left))) = 2; fold requires (succ (Ref f (Ref right))) = 2.
;     * (Using (f)) justifies the first step without unfolding left or right.
;     * (Using (left right)) justifies the same first step without unfolding f.
;     * (), (left), and (right) are each insufficient (Pending selection).
;   - Revisions:
;     * &rev-f     (f -> id, left=right=0) : only (Using (left right)) carries; value shifts 3 -> 2.
;     * &rev-right (right -> 1, f=const 1) : only (Using (f)) carries; value stays 3.
;     * &rev-both  (f -> id, right -> 1)   : distinct indices (1 != 2); both carries fail.
;   - Wrong-index negatives in &start: &bad-zero (index 0 != 2) and &bad-one (index 1 != 2).

!(import! &self interface)
!(import-as! &self mathematics math)

(= (make-mod $left-val $right-val $f-body)
   (module:install (quote (Source
     (Record (: Gauge (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
       (Constructors
         (seed (Pi A (Sort 0) (Pi n Nat (Pi val A (Gauge A n)))))
         (step (Pi A (Sort 0) (Pi n Nat (Pi child (Gauge A n) (Gauge A (succ n))))))
         (fork (Pi A (Sort 0) (Pi n Nat (Pi probe Nat (Pi next (Pi k Nat (Gauge A n)) (Gauge A (succ n)))))))))))
     (Record (: left  (Definition Nat $left-val)))
     (Record (: right (Definition Nat $right-val)))
     (Record (: f     (Definition (Pi x Nat Nat) $f-body)))))))

!(bind! &start     (make-mod zero zero (quote (fn x (succ zero)))))
!(bind! &rev-f     (make-mod zero zero (quote (fn x x))))
!(bind! &rev-right (make-mod zero (quote (succ zero)) (quote (fn x (succ zero)))))
!(bind! &rev-both  (make-mod zero (quote (succ zero)) (quote (fn x x))))

(= (gauge-fold $idx $s)
   (quote (IndG Gauge (Params Nat) (fn idx (fn g Nat))
     (Cases
       (Case seed (fn idx (fn v (succ v))))
       (Case step (fn idx (fn ch (fn ih (succ ih)))))
       (Case fork (fn idx (fn pr (fn nx (fn ih (succ (App ih idx))))))))
     (Indices $idx) $s)))

!(bind! &head (quote
  (IndG Gauge (Params Nat) (fn idx (fn g Nat))
    (Cases
      (Case seed (fn idx (fn v (succ v))))
      (Case step (fn idx (fn ch (fn ih (succ ih)))))
      (Case fork (fn idx (fn pr (fn nx (fn ih (succ (App ih idx))))))))
    (Indices (succ (Ref f (Ref right)))))))

!(bind! &subject  (quote (fork Nat (Ref f (Ref left)) (succ zero) (fn m Nat (seed Nat (Ref f (Ref left)) m)))))
!(bind! &x        (gauge-fold (quote (succ (Ref f (Ref right)))) &subject))
!(bind! &bad-zero (gauge-fold zero &subject))
!(bind! &bad-one  (gauge-fold (quote (succ zero)) &subject))

(= (norm-in $rev $term)
   (let (Judged $_k $_g $r) (App $rev (quote (type:normal $term)))
     (case $r
       (((Normal Nat $v) $v)
        ((Rejected $why $_q) (Rejected $why))
        ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other))))))

(= (carry-tag $res)
   (case $res
     (((Layer $_k $_src $_T $_out $_p) Layer)
      ((Rejected $why) (Rejected $why))
      ((SourceRefused $_r) SourceRefused)
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

; --- SUMMARY ---
!(let* (($t &x)
        ($rs (math:reviewer &start))
        ($rf (math:reviewer &rev-f))
        ($rr (math:reviewer &rev-right))
        ($rb (math:reviewer &rev-both))
        ($by-f  (interface:layer &start $t (Using (f)) 2000000))
        ($by-lr (interface:layer &start $t (Using (left right)) 2000000))
        ((Layer $_sf $_1 $_2 $out-f  (Using $_nf  $_rf  $pf))  $by-f)
        ((Layer $_sl $_3 $_4 $out-lr (Using $_nlr $_rlr $plr)) $by-lr)
        ($c-f-revf  (interface:carry-layer &start &rev-f     $t $by-f  2000000))
        ($c-lr-revf (interface:carry-layer &start &rev-f     $t $by-lr 2000000))
        ($c-f-revr  (interface:carry-layer &start &rev-right $t $by-f  2000000))
        ($c-lr-revr (interface:carry-layer &start &rev-right $t $by-lr 2000000))
        ($c-f-both  (interface:carry-layer &start &rev-both  $t $by-f  2000000))
        ($c-lr-both (interface:carry-layer &start &rev-both  $t $by-lr 2000000))
        ((Layer $_k1 $_5 $_6 $out-c-lr $_7) $c-lr-revf)
        ((Layer $_k2 $_8 $_9 $out-c-f  $_0) $c-f-revr))
   (TwoIndexReasons
     (Origin
       (ByF (car-atom $by-f))
       (ByLR (car-atom $by-lr))
       (SameNext (== $out-f $out-lr))
       (DiffProofs (not (== $pf $plr)))
       (ByEmpty (interface:layer &start $t (Using ()) 2000000))
       (ByLeftOnly (interface:layer &start $t (Using (left)) 2000000))
       (ByRightOnly (interface:layer &start $t (Using (right)) 2000000)))
     (Revisions
       (RevF     (FromF (carry-tag $c-f-revf))  (FromLR (carry-tag $c-lr-revf))
                 (SameCarriedNext (== $out-lr $out-c-lr))
                 (Native (norm-in $rf $t)) (Carried (norm-in $rf $out-c-lr)))
       (RevRight (FromF (carry-tag $c-f-revr))  (FromLR (carry-tag $c-lr-revr))
                 (SameCarriedNext (== $out-f $out-c-f))
                 (Native (norm-in $rr $t)) (Carried (norm-in $rr $out-c-f)))
       (RevBoth  (FromF (carry-tag $c-f-both))  (FromLR (carry-tag $c-lr-both))
                 (Native (norm-in $rb $t))))
     (StartValues
       (Native (norm-in $rs $t))
       (StepByF (norm-in $rs $out-f))
       (StepByLR (norm-in $rs $out-lr)))
     (WrongIndices
       (BadZero (Native (norm-in $rs &bad-zero))
                (LayerF  (car-atom (interface:layer &start &bad-zero (Using (f)) 2000000)))
                (LayerLR (car-atom (interface:layer &start &bad-zero (Using (left right)) 2000000))))
       (BadOne  (Native (norm-in $rs &bad-one))
                (LayerF  (car-atom (interface:layer &start &bad-one  (Using (f)) 2000000)))
                (LayerLR (car-atom (interface:layer &start &bad-one  (Using (left right)) 2000000)))))))
