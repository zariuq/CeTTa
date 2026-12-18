!(import! &self "proof/Naturals.metta")

; Determine whether an open equation is a useful candidate without
; constructing a typing graph for every abandoned reduction. This view
; has no proof result. The reader separately checks each operation.
(= (lean:peek $g $a)
   (let* (((Job $db $_cache) $g)
          ((Spine $h $xs) (lean:spine $db $a ()))
          ($_tick (lean:spend $g)))
     (case $h
       (((Lam $_n $_d $b)
         (if (== $xs ()) $h
             (lean:peek $g (lean:apps ($b (car-atom $xs)) (cdr-atom $xs)))))
        ((Global $_c $_slot $_us $_type (Definition $_i $body))
         (lean:peek $g (lean:apps $body $xs)))
        ((Global $name $_slot $us $_type (Recursor $_block $p $n $i $_k))
         (if (> (size-atom $xs) (+ $n $i))
             (lean:peek-rec $g $h $xs $name $us $p $n $i)
             (lean:apps $h $xs)))
        ((Proj $name $j $obj)
         (let* (((Structure $ctor $p $_i $_n $_eta) (lean:get $db Fields $name))
                ($v (lean:peek $g $obj))
                ((Spine $c $args) (lean:spine $db $v ())))
           (case $c
             (((Global $ctor $_slot $_us $_type $_body)
               (lean:peek $g (lean:apps (index-atom $args (+ $p $j)) $xs)))
              ($_ (lean:apps (Proj $name $j $v) $xs))))))
        ($_ (lean:apps $h $xs))))))

(= (lean:peek-rec $g $head $args $name $levels $p $n $i)
   (let* (((Job $db $_cache) $g)
          ((Split $fixed $rest) (lean:split $n $args))
          ((Split $indices $last) (lean:split $i $rest))
          (($major $extra) (decons-atom $last))
          ($v (lean:peek $g $major))
          ($form (case $v
                   (((NatValue $num) (lean:successor-form $db $num))
                    ($_ $v))))
          ((Spine $ctor $cargs) (lean:spine $db $form ())))
     (case (collapse (let (Global $c $_s $_us $_t $_op) $ctor (lean:get $db Arm (At $name $c))))
       ((((Clause $_a $m $rhs))
         (let* (((Declared $_slot $keys $_ty $_info) (lean:get $db Earlier $name))
                (false (== $rhs QuotLift))
                ($eq (lean:pending (proof:environment $keys $levels) () $rhs))
                ((Split $_ps $fields) (lean:split $p $cargs))
                (true (== (size-atom $fields) $m)))
           (lean:peek $g (lean:apps $eq (append $fixed (append $fields $extra))))))
        (() (lean:apps $head (append $fixed (append $indices (cons-atom $v $extra)))))))))

(= (lean:successor-form $db $n)
   (if (== $n 0) (lean:instance $db ("Nat" "zero") ())
       (App (lean:instance $db ("Nat" "succ") ()) (NatValue (- $n 1)))))

(= (lean:agrees $g $a $b)
   (if (lean:same $g 2 $a $b) true
       (let* (($x (lean:peek $g $a))
              ($y (lean:peek $g $b)))
         (if (lean:same $g 2 $x $y) true
             (case (Pair $x $y)
               (((Pair (NatValue $_a) (NatValue $_b)) false)
                ((Pair (App $f $v) (App $h $w))
                 (and (lean:agrees $g $f $h) (lean:agrees $g $v $w)))
                ((Pair (NatValue $u) $_v)
                 (let (Job $db $_cache) $g
                   (lean:agrees $g (lean:successor-form $db $u) $y)))
                ((Pair $_u (NatValue $v))
                 (let (Job $db $_cache) $g
                   (lean:agrees $g $x (lean:successor-form $db $v))))
                ($_ false)))))))

; The open cases determine the operation on all naturals by induction.
; Recursion on the second argument uses the predecessor, addition, or
; multiplication laws of the actual earlier declarations.
(= (lean:arithmetic-laws $g $op $f)
   (let* (((Job $db $_cache) $g)
          ($z (lean:instance $db ("Nat" "zero") ()))
          ($s (lean:instance $db ("Nat" "succ") ()))
          ($x (Local 0)) ($y (Local 1))
          ($sx (App $s $x)) ($sy (App $s $y))
          ($at (|-> ($a $b) (App (App $f $a) $b)))
          ($rec ($at $x $y))
          ($induct (|-> ($base $step)
            (and (lean:agrees $g ($at $x $z) $base)
                 (lean:agrees $g ($at $x $sy) $step)))))
     (case $op
       (("pred" (and (lean:agrees $g (App $f $z) $z)
                     (lean:agrees $g (App $f $sy) $y)))
        ("add" ($induct $x (App $s $rec)))
        ("sub" (let $p (lean:arith-function $g "pred")
                 ($induct $x (App $p $rec))))
        ("mul" (let $a (lean:arith-function $g "add")
                 ($induct $z (App (App $a $rec) $x))))
        ("pow" (let $m (lean:arith-function $g "mul")
                 ($induct (App $s $z) (App (App $m $rec) $x))))
        ($_ (let* ((true (or (== $op "ble") (== $op "beq")))
                   ($yes (lean:instance $db ("Bool" "true") ()))
                   ($no (lean:instance $db ("Bool" "false") ())))
              (and (lean:agrees $g ($at $z $z) $yes)
                (and (lean:agrees $g ($at $z $sy) (if (== $op "ble") $yes $no))
                  (and (lean:agrees $g ($at $sx $z) $no)
                       (lean:agrees $g ($at $sx $sy) $rec))))))))))

; The scope of this table is the immutable prefix of one document.
; An absent operation may be installed later, so cache successes only.
(= (lean:arith-function $g $op)
   (let (Job $db $_cache) $g
     (case (collapse (lean:get $db Arithmetic $op))
       ((($f) $f)
        (() (let* (($fn (lean:instance $db ("Nat" $op) ()))
                   ((Global $_c $_slot () $_t (Definition $_i $_v)) $fn)
                   (true (lean:arithmetic-laws $g $op $fn))
                   (true (lean:put $db Arithmetic $op $fn)))
              $fn))))))

; Keep the result out of the evidence. The consumer computes it from
; the admitted family, operation and operands.
(= (lean:arithmetic-value $g $op $m $n)
   (case $op
     (("add" (NatValue (+ $m $n)))
      ("sub" (NatValue (max 0 (- $m $n))))
      ("mul" (NatValue (* $m $n)))
      ("pow" (NatValue (proof:power $m $n (|-> ($cost) (lean:charge $g $cost)))))
      ("ble" (Truth (<= $m $n)))
      ("beq" (Truth (== $m $n)))
      ($_ (empty)))))

(= (lean:arithmetic-step $g $ctx $op $m $n)
   (let* (((Job $db $_cache) $g)
          ($_law (lean:arith-function $g $op))
          ($v (lean:arithmetic-value $g $op $m $n))
          ($p (lean:save $g $ctx ("NatOp" $op (str:number->string $m) (str:number->string $n)) ())))
     (case $v
       (((Truth $b)
         (let $ctor (if $b "true" "false")
           (Reduced (lean:instance $db ("Bool" $ctor) ()) (lean:instance $db ("Bool") ()) $p)))
        ((NatValue $_n) (Reduced $v (lean:instance $db ("Nat") ()) $p))))))

; Fold a constructor only when an operation actually needs its numeral.
(= (lean:fold-number $g $ctx $n)
   (let* (((Reduced $_v $t $p) (lean:expand-number $g $ctx $n)))
     (Reduced (NatValue $n) $t (lean:save $g $ctx ("Symm") ($p)))))

(= (lean:operand $g $ctx $value)
   (let $arg (lean:force $g $value)
     (case $arg
       (((Global ("Nat" "zero") $_s () $_t $_r) (lean:fold-number $g $ctx 0))
        ((App $f $x)
         (case (lean:force $g $f)
           (((Global ("Nat" "succ") $_s () $_t $_r)
             (case (lean:force $g $x)
               (((NatValue $n) (lean:fold-number $g $ctx (+ $n 1)))
                ($_ (lean:change-argument $g $ctx $f $x (lean:operand $g $ctx $x))))))
            ($_ (lean:reduce $g $ctx $arg)))))
        ($_ (lean:reduce $g $ctx $arg))))))

(= (lean:arithmetic $g $ctx $op $f $lhs $rhs)
   (let* (((Job $db $_cache) $g)
          (true (lean:get $db Options Compact))
          (true (proof:any-of ("add" "sub" "mul" "beq" "ble" "pow") (|-> ($name) (== $name $op)))))
     (case (lean:force $g $rhs)
       (((NatValue $n)
         (case (lean:force $g $lhs)
           (((NatValue $m) (lean:arithmetic-step $g $ctx $op $m $n))
            ($_ (let (App $opHead $_a) (lean:force $g $f)
                  (lean:change-function $g $ctx $rhs
                    (lean:change-argument $g $ctx $opHead $lhs (lean:operand $g $ctx $lhs))))))))
        ($_ (lean:change-argument $g $ctx $f $rhs (lean:operand $g $ctx $rhs)))))))
