!(import! &self relay_equations)
!(import! &self relay_levels)
!(import! &self relay_conversion)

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

(= (aff:read $name $first $second $prev)
   (let* (($z (eqs:clause $name $first)) ($s (eqs:clause $name $second)))
     (case ($z $s)
       ((((Base 1 $b) (Step 1 $t)) (aff:parts $name $z $s $prev))
        (((Step 1 $t) (Base 1 $b)) (aff:parts $name $s $z $prev))
        ($bad Outside)))))

(= (aff:emit $doc $x)
   (case $doc
     (((Source (Record (: $name (Pi n Nat (Pi m Nat Nat)))) (Record $r) (Record $s))
        (let* (($k (copy_term $index)) ($a (copy_term $gain)) ($b (copy_term $offset))
               ($left (copy_term $depth))
               ($prior (quote (Prior $k $a $b))))
          (case (aff:read $name $r $s $prior)
            (((Maps $m $v $gainNext $offsetNext)
                (quote (Lowered
                  (fn n (scan-nat n 0 $m $v))
                  (= (scan-nat $left $k $a $b)
                    (if (<= $left 0)
                        (+ (* $a $x) $b)
                        (scan-nat (- $left 1) (+ $k 1) $gainNext $offsetNext))))))
             ($bad Outside)))))
      ($other Outside))))

(= (aff:source $module)
   (case (module:inspect $module)
     (((Source $sig $r $s (Record $decl))
        (aff:align (quote (Source $sig $r $s)) $decl))
      ((Source $sig $r $s (Record $decl) (Record (: $name (Opaque $T $p))))
        (aff:align (quote (Source $sig $r $s)) $decl))
      ($other Outside))))

(= (aff:align $doc $decl)
   (case (eqs:elaborate $doc)
     (((: $name $def)
        (if (== $decl (quote (: $name $def))) $doc MismatchedDefinition))
      ($other Outside))))

; A working copy has its own single equation. Keep the unoptimized
; source in the immutable module; never install a submitted plan.
(= (aff:lower $module $x)
   (if (level:natural $x)
     (case (aff:source $module)
       ((MismatchedDefinition MismatchedDefinition)
        ($doc (aff:emit $doc $x))))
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

(= (aff:stats (EquationMethod $local $method)) (method:stats $method))
(= (aff:apply (EquationMethod $local $method) $n)
   (if (level:natural $n)
       (in $local (if (method:valid $method) (App $method $n) Changed))
       BadArgument))
(= (aff:plan (EquationMethod $local $method)) (method:plan $method))

; Check a plan as data, rebuilding only its source in a fresh Space.
(= (aff:review $module $x $plan)
   (case (aff:lower $module $x)
     (((Lowered $fn $equation)
         (new $local
           (let $_ (add-atom $local $equation)
             (in $local (method:check $fn $plan)))))
      ($other $other))))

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
