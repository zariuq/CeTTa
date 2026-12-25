!(import-as! &self equations eqs)
!(import! &self level)
!(import-as! &self conversion conv)
!(import! &self pattern)

; For fixed depth the remaining natural argument x occurs only as
; g*x+b. Find both coefficients under the original clause's scope.
; An earlier call substitutes its map, not an earlier result.
(= (aff:analyse $name $context $body)
   (case (scope:view $body)
     (((Bound 0) (Affine 1 0))
      ((Bound 1) (case $context (((Prior $k $m $b) (Affine 0 $k)) ($bad Outside))))
      ((Leaf zero) (Affine 0 0))
      ((Children ($op $x))
        (if (== (scope:view $op) (Leaf succ))
          (case (aff:analyse $name $context $x)
            (((Affine $g $v) (let $w (aff:inc $context $v) (quote (Affine $g $w))))
             ($miss Outside)))
          Outside))
      ((Children ($f $prev $arg))
        (if (and (== (scope:view $f) (Leaf $name)) (== (scope:view $prev) (Bound 1)))
          (case $context
            (((Prior $i $m $b)
               (case (aff:analyse $name $context $arg)
                  (((Affine $g $v) (quote (Affine (* $m $g) (+ (* $m $v) $b))))
                   ($bad Outside))))
             ($bad Outside)))
          Outside))
      ($bad Outside))))
(= (aff:inc $context $x)
    (if (== $context Initial) (+ $x 1) (quote (+ $x 1))))

(= (aff:parts $name (Base 1 $z) (Step 1 $s) $prior)
   (case (Summary (aff:analyse $name Initial $z) (aff:analyse $name $prior $s))
      (((Summary (Affine $g0 $b0) (Affine $g1 $b1))
        (quote (Maps $g0 $b0 $g1 $b1)))
       ($other Outside))))

; Recognize the affine grammar without allocating a speculative loop.
(= (aff:fragment $name $step $body)
   (case (scope:view $body)
     (((Bound 0) True)
      ((Bound 1) $step)
      ((Leaf zero) True)
      ((Children ($op $x))
       (and (== (scope:view $op) (Leaf succ)) (aff:fragment $name $step $x)))
      ((Children ($op $k $x))
       (and $step (and (== (scope:view $op) (Leaf $name))
                  (and (== (scope:view $k) (Bound 1)) (aff:fragment $name $step $x)))))
      ($other False))))

(= (aff:emit $name $base $step $x)
   (let* (($k (copy_term $index)) ($a (copy_term $gain)) ($b (copy_term $offset))
          ($left (copy_term $depth))
          ($prior (quote (Prior $k $a $b))))
     (case (aff:parts $name (Base 1 $base) (Step 1 $step) $prior)
       (((Maps $m $v $gainNext $offsetNext)
         (quote (Lowered
           (fn n (scan-nat n 0 $m $v))
           (= (scan-nat $left $k $a $b)
             (if (<= $left 0)
                 (+ (* $a $x) $b)
                 (scan-nat (- $left 1) (+ $k 1) $gainNext $offsetNext))))))
        ($bad Outside)))))

(= (aff:source $module)
   (case (module:inspect $module)
     (((Source $sig $r $s (Record $decl))
        (aff:align (quote (Source $sig $r $s)) $decl))
      ((Source $sig $r $s (Record $decl) (Record (: $name (Opaque $T $p))))
        (aff:align (quote (Source $sig $r $s)) $decl))
      ($other Outside))))

; Check the two methods where they actually bind, without calling
; eqs:generate. A recursive call becomes an application of the induction
; hypothesis. Under any further lambda the predecessor is still outermost.
(= (eqs:aligned-args $prior $name $width $step $xs $ys)
   (if (== (size-atom $xs) (size-atom $ys))
      (foldl-atom (range-atom 0 (size-atom $xs)) True $ok $i
        (if $ok (eqs:aligned $prior $name $width $step
                    (index-atom $xs $i) (index-atom $ys $i)) False))
      False))

(= (eqs:predecessor $prior $name $width $last $args $target)
   (case ($width $args $target)
     (((0 ($k) (Bound $i))
       (and (== $i $last) (== (scope:view $k) (Bound $last))))
      ((1 ($k $x) (Children ($app $ih $y)))
       (if (and (== (scope:view $k) (Bound $last))
                (and (== (scope:view $app) (Leaf App))
                     (== (scope:view $ih) (Bound $last))))
           (eqs:aligned $prior $name $width True $x $y) False))
      ($bad False))))

(= (eqs:operator $prior $name $width $step $last $op $args $target)
   (if (== $op $name)
      (if $step (eqs:predecessor $prior $name $width $last $args $target) False)
      (case $target
        (((Children $parts)
          (let ($head $tail) (decons-atom $parts)
            (if (eqs:allowed $op)
               (if (== (scope:view $head) (Leaf $op))
                  (eqs:aligned-args $prior $name $width $step $args $tail) False)
               (if (and (== (eqs:arity $prior $op) (size-atom $args))
                        (and (== (scope:view $head) (Leaf Ref)) (not (== $tail ()))))
                  (let ($ref $xs) (decons-atom $tail)
                     (if (== (scope:view $ref) (Leaf $op))
                        (eqs:aligned-args $prior $name $width $step $args $xs) False))
                  False))))
         ($bad False)))))

(= (eqs:aligned $prior $name $width $step $source $value)
   (let* (($last (- (pattern:width $source) 1)) ($target (scope:view $value)))
     (case (scope:view $source)
       (((Bound $i)
          (== $target (Bound (if (and $step (== $i $last)) (+ 1 $i) $i))))
        ((Leaf $v)
          (and (or (or (== $v Nat) (== $v Bool))
                   (or (== $v zero) (or (== $v True) (== $v False))))
               (== $target (Leaf $v))))
        ((Children $parts)
         (let ($head $args) (decons-atom $parts)
           (case (scope:view $head)
             (((Leaf $op) (eqs:operator $prior $name $width $step $last $op $args $target))
              ($bad False)))))
        ($bad False)))))

; Binary Nat only. The argument can be on the lhs or bound in the rhs.
(= (eqs:method-body 0 $term) $term)
(= (eqs:method-body 1 $term)
   (case (scope:view $term)
     (((Children ($op $body)) (if (== (scope:view $op) (Leaf Lam)) $body Outside))
      ($bad Outside))))
(= (eqs:accepts-methods $prior $name $width $z $s $record)
   (case $record
     (((Record (: $key (Definition (Pi n Nat (Pi m Nat Nat))
        (fn arg (IndG Nat (Params) (fn z (Pi x Nat Nat))
          (Cases (Case zero $base) (Case succ (fn k (fn ih (ctx $next k ih)))))
          (Indices) arg)))))
       (if (and (== $name $key) (or (== $width 0) (== $width 1)))
         (and (eqs:aligned $prior $name $width False $z
                  (eqs:method-body $width (Contextual 0 $base)))
              (eqs:aligned $prior $name $width True $s (eqs:method-body $width $next)))
         False))
      ($bad False))))

(= (aff:align $doc $decl)
   (case (eqs:group () $doc)
     (((Clauses $name (Pi n Nat (Pi m Nat Nat)) 1 $base $step)
        (if (eqs:accepts-methods () $name 1 $base $step (quote (Record $decl)))
            (if (and (aff:fragment $name False $base) (aff:fragment $name True $step))
                (Recurrence $name $base $step) Outside)
            MismatchedDefinition))
      ($other Outside))))

; A working copy has its own single equation. Keep the unoptimized
; source in the immutable module; never install a submitted plan.
(= (aff:lower $module $x)
   (if (level:natural $x)
     (case (aff:source $module)
       (((Recurrence $name $base $step) (aff:emit $name $base $step $x))
        ($bad $bad)))
     BadArgument))

(= (aff:prepare $module $x)
   (case (aff:lower $module $x)
     (((Lowered $fn $equation)
        (new $local
          (let* (($_ (add-atom $local $equation))
                 ($method (in $local (method:prepare $fn))))
            (if (in $local (method:valid $method))
                (EquationMethod $local $method) NotPrepared))))
      ($other $other))))

(= (aff:temp $i $arity)
   (if (level:natural $i) (and (>= $i $arity) (< $i 4294967295)) False))
(= (aff:immediate $n)
   (if (level:natural $n) (< $n 9223372036854775808) False))
(= (aff:stats (EquationMethod $local $method)) (method:stats $method))
(= (aff:apply (EquationMethod $local $method) $n)
   (if (level:natural $n)
       (in $local (if (method:valid $method) (App $method $n) Changed))
       BadArgument))
(= (aff:plan (EquationMethod $local $method)) (method:plan $method))

; A scan updates two quantities: the gain and the offset of its
; function argument. Follow those quantities back through the supplied
; slots. Only input positions, not temporary names, have fixed roles.
(= (aff:writer $writes $arg)
   (case $arg
     (((Slot $i)
       (foldl-atom $writes Missing $found (Set $j $op $a $b)
         (if (== $i $j) (quote (By $op $a $b)) $found)))
      ($else Missing))))

(= (aff:step-agrees $writes $name $term $g $v)
   (case (scope:view $term)
     (((Bound 0) (== ($g $v) (1 0)))
      ((Bound 1) (== ($g $v) (0 (Slot 1))))
      ((Leaf zero) (== ($g $v) (0 0)))
      ((Children ($op $x))
       (case (aff:writer $writes $v)
         (((By + $w 1)
           (if (== (scope:view $op) (Leaf succ))
               (aff:step-agrees $writes $name $x $g $w) False))
          ($else False))))
      ((Children ($f $k $arg))
       (if (and (== (scope:view $f) (Leaf $name)) (== (scope:view $k) (Bound 1)))
         (case ((aff:writer $writes $g) (aff:writer $writes $v))
           ((((By * (Slot 2) $a) (By + $mid (Slot 3)))
             (case (aff:writer $writes $mid)
               (((By * (Slot 2) $b) (aff:step-agrees $writes $name $arg $a $b))
                ($else False))))
            ($else False)))
         False))
      ($else False))))

(= (aff:ready $writes $arg)
   (case $arg
     (((Slot $i)
       (if (level:natural $i) (or (< $i 4) (not (== (aff:writer $writes $arg) Missing))) False))
      ($literal (aff:immediate $literal)))))

; Read every operand, including those of dead instructions. A label
; has one producer per straight-line path and may not hide an input.
(= (aff:consume $past $row)
   (case $past
     (((Writes $ws)
       (case $row
         (((Set $i $op $a $b)
           (if (and (and (aff:temp $i 4) (or (== $op +) (or (== $op *) (== $op -))))
                 (and (== (aff:writer $ws (Slot $i)) Missing)
                      (and (aff:ready $ws $a) (aff:ready $ws $b))))
               (Writes (cons-atom $row $ws)) Invalid))
          ((Tail scan-nat ($n $k $g $v))
           (if (and (== (aff:writer $ws $n) (By - (Slot 0) 1))
                    (== (aff:writer $ws $k) (By + (Slot 1) 1)))
               (Next $ws $g $v) Invalid))
          ($other Invalid))))
      ($else Invalid))))

(= (aff:scan $name $step $x $block)
   (if (if (== (get-metatype $block) Expression) (> (size-atom $block) 7) False)
      (let* (($head (map-atom (range-atom 0 7) $i (index-atom $block $i)))
             ($body (range-atom 7 (size-atom $block))))
        (case $head
          (((scan-nat 4 1 (Unless 5 <= (Slot 0) 0)
                    (Set $i * (Slot 2) $p)
                    (Set $j + (Slot $src) (Slot 3))
                    (Return (Slot $out)))
             (if (and (and (aff:temp $i 4) (aff:temp $j 4))
                      (and (not (== $i $j)) (== ($x $i $j) ($p $src $out))))
               (case (foldl-atom $body (Writes ()) $state $idx
                       (aff:consume $state (index-atom $block $idx)))
                 (((Next $ws $g $v) (aff:step-agrees $ws $name $step $g $v))
                  ($else False)))
               False))
           ($other False))))
      False))

(= (aff:review $module $x $plan)
   ; Matching must not instantiate a hole in the submitted evidence.
   (case (scope:generalize $plan)
     (((Contextual 0 $closed) (aff:read-plan $module $x $closed))
      ($open different))))
(= (aff:read-plan $module $x $plan)
   (if (level:natural $x)
     (case (aff:source $module)
       (((Recurrence $name $base $step)
         (case (aff:analyse $name Initial $base)
           (((Affine $m $b)
             (case $plan
               (((IntegerMethod (scan-nat <= + * -)
                   (Entry 1 0 (Tail scan-nat ((Slot 0) 0 $g $v))) $scan)
                 (if (and (aff:immediate $x) (and (aff:immediate $m) (aff:immediate $b)))
                    (if (and (== ($m $b) ($g $v)) (aff:scan $name $step $x $scan))
                        matches different)
                    outside-fragment))
                ($other different))))
            ($other Outside))))
        ($bad $bad)))
     BadArgument))

; Scope each source clause independently. An optional theorem is
; not used to justify the plan. It remains in the source module.
(= (aff:records $module)
    (case (module:scoped $module)
       (((ScopedRecords $sig $r $s $d)
           (quote (ScopedRecords $sig $r $s $d)))
        ((ScopedRecords $sig $r $s $d (Contextual 0 (: $name (Opaque $T $p))))
           (quote (ScopedRecords $sig $r $s $d)))
        ($bad Outside))))

(= (aff:article $module $x $plan)
   (let $rows (aff:records $module)
     (if (== $rows Outside) Outside (quote (EquationPlan $rows $x $plan)))))

; The host chooses the service. Run only a freshly generated local
; method. An old receipt or an arbitrary register list is not callable.
(= (aff:reviewed $service $authority $module $x)
   (let $p (aff:prepare $module $x)
      (case $p
         (((EquationMethod $local $handle)
            (let* (($article (aff:article $module $x (method:plan $handle)))
                   ($answer (conv:audit $service $authority (cons-atom $article ()))))
              (case $answer
                (((Audited $who ((Receipt $hash Established))) (Reviewed $who $hash $p))
                 ($else (NotReviewed $else))))))
          ($bad (NotReviewed $bad))))))

; Keep a method across a change in equations. This requests agreement
; on all numerical inputs, not identical code, proofs or running costs.
; The returned method still checks its own working Space on every call.
(= (aff:reuse $service $authority $old $fresh $x (EquationMethod $local $handle))
   (if (in $local (method:valid $handle))
       (let* (($a (aff:records $old)) ($b (aff:records $fresh))
              ($plan (method:plan $handle))
              ($article (quote (EquationReuse $a $x $plan $b))))
          (case (conv:audit $service $authority (cons-atom $article ()))
             (((Audited $who ((Receipt $hash Established)))
                (Reviewed $who $hash (EquationMethod $local $handle)))
              ($other (NotReviewed $other)))))
       (NotReviewed Changed)))
