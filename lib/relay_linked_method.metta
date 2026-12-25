; A binary helper on natural numbers is summarized as
; c + d*x + n*(a + b*x). Only numeric answers use this reading.
!(import-as! &self affine aff)
!(import! &self affine (eqs:accepts-methods))
!(import! &self level)
!(import-as! &self conversion conv)
!(import-as! &self equations eqs)

(= (link:value (Map $c $d $a $b) $n $x)
   (+ (+ $c (* $d $x)) (* $n (+ $a (* $b $x)))))
(= (link:find $env $name)
   (foldl-atom $env Outside $old (Entry $op $rule)
     (if (== $op $name) $rule $old)))

; Evaluate the clause at argument x and hypothetical previous result y.
; Substitute y only for a predecessor call on that same argument.
(= (link:probe $env $name $step $body $x $y)
   (case (scope:view $body)
      (((Bound 0) $x)
       ((Leaf zero) 0)
       ((Children ($op $u))
         (if (== (scope:view $op) (Leaf succ))
             (let $v (link:probe $env $name $step $u $x $y)
               (if (== $v Outside) Outside (+ 1 $v))) Outside))
       ((Children ($op $u $v))
         (case (scope:view $op)
            (((Leaf App)
               (case (scope:view $u)
                 (((Children ($f $arg)) (link:call $env $name $step $f $arg $v $x $y))
                  ($bad Outside))))
             ($other (link:call $env $name $step $op $u $v $x $y)))))
       ($bad Outside))))

; A saturated call and an application of a returned function have
; the same two arguments only after the name's arity has been checked.
(= (link:call $env $name $step $op $u $v $x $y)
   (case (scope:view $op)
     (((Leaf $f)
        (if (== $f $name)
            (if (and $step (and (== (scope:view $u) (Bound 1))
                                 (== (scope:view $v) (Bound 0)))) $y Outside)
            (link:invoke $env $name $step $f $u $v $x $y)))
      ($bad Outside))))

(= (link:invoke $env $name $step $f $u $v $x $y)
   (let* (($rule (link:find $env $f))
          ($n (link:probe $env $name $step $u $x $y))
          ($m (link:probe $env $name $step $v $x $y)))
     (case $rule
       (((Map $c $d $a $b)
          (if (or (== $n Outside) (== $m Outside)) Outside
              (link:value $rule $n $m)))
        ($bad Outside)))))

; In a polynomial over the naturals, a zero second difference on
; the diagonal excludes mixed and higher terms. The fourth reading
; distinguishes the two remaining slopes.
(= (link:line $env $name $step $body)
   (let $a (link:probe $env $name $step $body 0 0)
     (if (== $a Outside) Outside
       (let* (($c (link:probe $env $name $step $body 1 1))
              ($d (link:probe $env $name $step $body 2 2)))
         (if (== (+ $a $d) (* 2 $c))
             (let $b (link:probe $env $name $step $body 1 0)
               (Line $a (- $b $a) (- $c $b)))
             Nonlinear)))))

(= (link:combine $env $name $base $step)
   (case (link:line $env $name False $base)
     (((Line $c $d 0)
        (case (link:line $env $name True $step)
          (((Line $a $b 1) (Map $c $d $a $b))
           ((Line $a $b $other) NotTranslation)
           ($bad $bad))))
      ($bad $bad))))

; Peel only a source lambda. Its body already has exactly the scope
; of a saturated clause: last input at zero, predecessor at one.
(= (link:peel $body)
   (case (scope:view $body)
      (((Children ($op $value))
         (if (== (scope:view $op) (Leaf Lam)) $value Outside))
       ((Children ($op $domain $value))
         (if (and (== (scope:view $op) (Leaf Lam)) (== (scope:view $domain) (Leaf Nat)))
             $value Outside))
       ($bad Outside))))

(= (link:clauses $env $name $width $z $t)
   (if (== $width 1) (link:combine $env $name $z $t)
     (if (== $width 0)
         (link:combine $env $name (link:peel $z) (link:peel $t)) Outside)))

; A numerical summary requires the actual checked methods to agree with
; the scoped equations. Inspect the declaration; never elaborate it again.
(= (link:entry $env $prior $sig $first $second $decl)
   (case (eqs:group $prior (quote (Source $sig $first $second)))
     (((Clauses $name $type $width $z $s)
       (if (== $type (quote (Pi n Nat (Pi m Nat Nat))))
         (let* (($base (eqs:link Recover $z False)) ($step (eqs:link Recover $s False)))
           (if (eqs:accepts-methods $prior $name $width $base $step $decl)
              (link:add $env $prior $name (+ $width 1) (link:clauses $env $name $width $base $step))
              MismatchedDefinition))
         (case ($decl (scope:view (Contextual 0 $type)))
           ((((Record (: $key (Definition $T $value)))
              (Children ((Contextual 0 Pi) (Contextual 0 Nat) $tail)))
             (if (and (== $key $name) (== $T $type))
                 (link:add $env $prior $name (+ $width 1) Outside)
                 MismatchedDefinition))
            ($bad Outside)))))
      ($other Outside))))

(= (link:add $env $prior $name $arity $result)
    (Analyzed (cons-atom (Entry $name $result) $env)
              (cons-atom (Arity $name $arity) $prior)))

(= (link:step $rows $n $state $i)
   (case $state
     (((Analyzed $env $prior)
        (let* (($j (* 3 $i))
               ($sig (index-atom $rows $j))
               ($r (index-atom $rows (+ 1 $j)))
               ($s (index-atom $rows (+ 2 $j)))
               ($decl (index-atom $rows (+ (* 3 $n) $i))))
          (link:entry $env $prior $sig $r $s $decl)))
      ($why $why))))

(= (link:summary $module)
   (let $doc (module:inspect $module)
     (if (== (get-metatype $doc) Expression)
        (let* (($rows (cdr-atom $doc)) ($size (size-atom $rows)) ($n (// $size 4)))
          (if (and (> $n 0) (or (== (% $size 4) 0)
                   (and (== (% $size 4) 1)
                        (case (index-atom $rows (- $size 1))
                          (((Record (: $proof (Opaque $type $p))) True) ($other False))))))
             (case (foldl-atom (range-atom 0 $n) (Analyzed () ()) $state $i
                     (link:step $rows $n $state $i))
               (((Analyzed $env $prior) (Linked $env)) ($bad $bad)))
             Outside))
        Outside)))

; A numeral fixes the second argument. (Depth n) fixes the first,
; leaving precisely the argument awaited by the returned function.
(= (link:coefficients $summary $name $fixed)
   (case $summary
     (((Linked $env)
        (let $form (link:find $env $name)
          (case $fixed
             (((Depth $n)
                (case $form
                  (((Map $c $d $a $b) (link:parameter (Map $c $a $d $b) $n))
                   ($bad $bad))))
              ($x (link:parameter $form $x))))))
      ($bad $bad))))

(= (link:parameter $form $x)
   (if (level:natural $x)
      (case $form
        (((Map $c $d $a $b)
          (let* (($initial (+ $c (* $d $x))) ($gain (+ $a (* $b $x))))
            (Line $initial $gain)))
         ($bad $bad)))
      BadArgument))

(= (link:specialize $summary $name $x)
   (case (link:coefficients $summary $name $x)
     (((Line $initial $gain) (quote (Lowered (fn n (+ $initial (* n $gain))))))
      ($other $other))))

(= (link:lower $module $name $x)
    (link:specialize (link:summary $module) $name $x))

(= (link:method $lowered)
    (case $lowered
       (((Lowered $fn)
          (new $local
            (let $method (in $local (method:prepare $fn))
              (if (in $local (method:valid $method))
                  (EquationMethod $local $method) NotPrepared))))
        ($bad $bad))))

(= (link:prepare $module $name $x)
    (link:method (link:lower $module $name $x)))

; Analyze one immutable source once, preserving request order. Each
; successful request receives its own working Space, method and counters.
(= (link:prepare-many $module $requests)
    (if (== $requests ()) ()
      (let $summary (link:summary $module)
        (map-atom $requests $request
          (case $request
            ((($name $x) (link:method (link:specialize $summary $name $x)))
             ($bad BadRequest)))))))

; Observe a multiply followed by an add, with no preferred allocation
; of the two temporaries. Compare the operands to the mathematical line.
(= (link:review $module $name $x $plan)
   (case (scope:generalize $plan)
     (((Contextual 0 $closed) (link:read-plan $module $name $x $closed))
      ($open different))))
(= (link:read-plan $module $name $x $plan)
   (case (link:coefficients (link:summary $module) $name $x)
     (((Line $initial $gain)
       (case $plan
         (((IntegerMethod (+ *) (Entry 1 0 (Set $i * (Slot 0) $a)
                                           (Set $j + $b (Slot $u)) (Return (Slot $v))))
           (if (and (aff:immediate $initial) (aff:immediate $gain))
             (if (and (and (aff:temp $i 1) (aff:temp $j 1))
                      (and (not (== $i $j))
                           (and (== ($i $j) ($u $v)) (== ($initial $gain) ($b $a)))))
                 matches different)
             outside-fragment))
          ($bad different))))
      ($bad $bad))))

(= (link:reuse $module $name $x (EquationMethod $local $method))
    (if (in $local (method:valid $method))
        (link:review $module $name $x (method:plan $method))
        Changed))

; A receiver may independently check numerical equivalence. The request
; contains the actual scalar plan, not our proposed arithmetic summary.
(= (link:article $module $name $x $plan)
    (let $rows (module:scoped $module)
       (quote (LinkedPlan $rows $name $x $plan))))

(= (link:check-many $service $authority $module $claims)
   (let* (($rows (module:scoped $module))
          ($articles (map-atom $claims $item
             (case $item
               (((Claim $name $x $plan) (quote (LinkedPlan $rows $name $x $plan)))
                ($bad Outside))))))
     (conv:audit $service $authority $articles)))

; Reuse only a locally held method. Review concerns the named mathematical
; entry, not the current state of the method's own working Space.
(= (link:reviewed $service $authority $module $name $x $candidate)
   (case $candidate
     (((EquationMethod $local $handle)
        (let* (($plan (method:plan $handle))
               ($article (link:article $module $name $x $plan))
               ($answer (conv:audit $service $authority (cons-atom $article ()))))
          (case $answer
            (((Audited $who ((Receipt $hash Established)))
               (if (in $local (method:valid $handle))
                 (Reviewed $who $hash $candidate) (NotReviewed Changed)))
             ($bad (NotReviewed $bad))))))
      ($bad (NotReviewed NotPrepared)))))
