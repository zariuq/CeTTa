; Replay a parametric proof once. Return its two written instances,
; retaining the original terms in the types. Unlike normalization, this
; must not evaluate the very computations the question is about.
!(import! &self family-equations (tel:apply))
!(import! &self judgment)
!(import! &self relay (reverse))
!(import-as! &self mathematics math)
!(import-as! &self equations eqs)

; Selection already replayed the article against its original rules.
; A locally prepared plan keeps that article and both observations.
; Never accept a purported plan as a proof from a sender.
(= (interface:plan $m $schema $budget)
   (let $route (interface:translate-one $m $schema $budget)
     (case $route
       (((Translation $key $slots $src (Has $t $a) $proof)
          (let* (($review (math:reviewer $m)) ($dst (quote (Has $t $a)))
                 ($f (quote (Ann $a $t))))
             (Prepared $route
                (fn args (interface:instance $review $key $src $dst args))
                (fn args (interface:run $review $f args)))))
        ($bad $bad)))))

(= (interface:instances $m $schema $packet $budget)
   (case (interface:replay $m $schema $packet $budget)
     (((Translation $key $slots $src $dst $proof)
       (let $review (math:reviewer $m)
          (Ready (fn args (interface:instance $review $key $src $dst args)))))
      ($bad $bad))))

(= (interface:object $t $T $arg)
   (let $app (quote (App (Ann $T $t) $arg))
     (case (scope:view (Contextual 0 $t))
       (((Children ($op $domain $body))
          (if (== (scope:view $op) (Leaf Lam))
             (tel:apply $body (cons-atom $arg ())) $app))
        ((Children ($op $body))
          (if (== (scope:view $op) (Leaf Lam))
             (tel:apply $body (cons-atom $arg ())) $app))
        ($other $app)))))

; The checked subject carries formation evidence for intermediate types
; that would no longer synthesize on their own. Never inspect a later
; argument to decide whether an earlier one was admissible.
(= (interface:read-spine $review $key $term $xs)
   (let $reply (App $review (quote (type:spine $term $xs)))
     (case $reply
       (((Judged $id $ask (Spine $path $T $status))
          (if (== $id $key)
            (case $status
              ((Done (quote (Progress $T $path () Done)))
               ($halt
                 (let* (($left (foldl-atom $path $xs $tail $_ (cdr-atom $tail)))
                        ($why (interface:halt $review $status (car-atom $left) $reply)))
                   (quote (Progress $T $path $left $why))))))
            ChangedSignature))
        ($bad (SourceRefused $bad))))))

; Return a stand-alone diagnostic only when there really is one.
; In particular, a projected domain can depend on a checking context.
(= (interface:halt $review $status $x $reply)
   (case $status
     ((NotFunction (Outside telescope))
      (($verdict $reason $A)
        (let* (($trial (App $review (quote (type:check $x $A))))
               ($note (case $trial
                 (((Judged $key $q ($tag $why $original))
                    (if (and (== $verdict $tag) (== $reason $why)) $trial $reply))
                  ($other $reply)))))
          (if (== $verdict Rejected) (quote (ArgumentRefused $note))
             (quote (ArgumentPending $note))))))))

(= (interface:instance-step (Has $t $T) ($kind $x $question))
   (let* (($pi (if (== $kind Opened) $question $T))
          ((Children ((Contextual 0 Pi) $_ $B)) (scope:view (Contextual 0 $pi)))
          ($U (tel:apply $B (cons-atom $x ())))
          ($u (interface:object $t $T $x)))
     (quote (Has $u $U))))

(= (interface:at $review $key (Has $t $T) $xs)
   (case (interface:read-spine $review $key (quote (Ann $T $t)) $xs)
     (((Progress $inferred $path () Done)
        (let (Has $u $U) (foldl-atom $path (quote (Has $t $T)) $op $step
                                (interface:instance-step $op $step))
          (case (App $review (quote (type:check $u $U)))
            (((Judged $sig $q (Checked $type))
               (if (== $sig $key) (quote (Has $u $U)) ChangedSignature))
             ($bad (InstanceRefused $bad))))))
      ((Progress $U $path $left $why) $why)
      ($bad $bad))))

(= (interface:instance $review $key $src $dst $args)
   (if (not (== (get-metatype $args) Expression)) (Outside arguments)
     (case (scope:generalize $args)
       (((Contextual 0 $xs)
         (let $left (interface:at $review $key $src $xs)
           (case $left
             (((Has $t $T)
               (let $right (if (== $src $dst) $left (interface:at $review $key $dst $xs))
                 (case $right
                   (((Has $u $U) (quote (Instance $key $xs $left $right)))
                    ($bad $bad)))))
              ($bad $bad)))))
        ($open (Outside open))))))

; The complete application is the question. Neither a type for the
; prefix in isolation nor a normal form of the call is requested.
(= (interface:prefix $m $call $budget)
   (interface:cut $m $call Select $budget))
(= (interface:prefix $m $call (Using $names) $budget)
   (interface:cut $m $call (quote (Using $names)) $budget))
(= (interface:prefix $m $call (Without $names) $budget)
   (interface:cut $m $call (quote (Without $names)) $budget))
(= (interface:replay-prefix $m $call $packet $budget)
   (interface:cut $m $call (quote (Replay $packet)) $budget))

(= (interface:carry-prefix $origin $target $call $packet $budget)
   (case (interface:replay-prefix $origin $call $packet $budget)
     (((Prefix $id $ask $result $proof)
       (interface:receive-prefix $target $call $result $proof $budget))
      ($bad (OriginRefused $bad)))))

(= (interface:receive-prefix $target $call $result $proof $budget)
   (case (math:stamp $target)
     (((Signature $new)
       (interface:replay-prefix $target $call (quote (Prefix $new $call $result $proof)) $budget))
      ($bad (TargetRefused $bad)))))

(= (interface:cut $m $call $mode $budget)
   (case (scope:generalize (quote ($call $mode)))
     (((Contextual 0 ((Call $f $early $later) $action))
       (if (and (== (get-metatype $early) Expression) (== (get-metatype $later) Expression))
         (let* (($before (interface:spine $f $early))
                ($full (interface:spine $before $later))
                ($review (math:reviewer $m)))
           (case (App $review (quote (type:infer $full)))
             (((Judged $key $q (Typed $T))
                (let* (($n (foldl-atom $early FirstRow $s $_ (AfterRow $s)))
                       ($k (foldl-atom $later FirstRow $s $_ (AfterRow $s))))
                   (interface:cut-at $m $review $key $call $full $n $k $action $budget)))
              ($bad (SourceRefused $bad)))))
         (Outside arguments)))
      ((Contextual 0 $other) (Outside call))
      ($open (Outside open)))))

; A single equality at a function type can be used many times.
; Only the method goes through the cut judgment. The arguments below
; the cut are fresh receiver-side premises, not holes in a proof.
(= (interface:prepare-prefix $m $head $budget)
   (interface:begin-prefix $m $head (interface:prefix $m $head $budget) () $budget))

(= (interface:open-prefix $m $head $article $budget)
   (interface:begin-prefix $m $head
      (interface:replay-prefix $m $head $article $budget) () $budget))

(= (interface:begin-prefix $m $head $p $args $budget)
   (case $p
     (((Prefix $key (Call $f $early ()) $result $proof)
       (let* (((Has $raw $T) (interface:exact-cut $result))
              ($guard (case $result
                        (((Anchored $t (Has $checked $type)) $checked)
                         ($other $raw))))
              ($start (quote (Application $key $head $raw (Has (Ann $T $guard) $T))))
              ($review (math:reviewer $m)))
         (interface:save-call $review $p (interface:extend $review $start $args) $budget)))
      ((Prefix $key $q $value $proof) (Outside supplied))
      ($bad $bad))))

; In contrast to interface:at, do not beta-reduce a late application.
; Keep a checking annotation at the boundary, *before* any arguments.
(= (interface:extend $review (Application $key (Call $f $early $prior) $raw (Has $term $T)) $args)
   (if (== (get-metatype $args) Expression)
     (case (scope:generalize $args)
       (((Contextual 0 ())
          (quote (Application $key (Call $f $early $prior) $raw (Has $term $T))))
        ((Contextual 0 $xs)
         (case (interface:read-spine $review $key $term $xs)
           (((Progress $U $path $rest $why)
              (let* (($new (map-atom $path ($kind $x $question) $x))
                     ($all (eqs:append $prior $new))
                     ($exact (interface:spine $raw $new))
                     ($checked (interface:spine $term $new))
                     ($view (quote (Application $key (Call $f $early $all) $exact (Has $checked $U)))))
                 (if (== $rest ()) $view (quote (Stopped $why $rest $view)))))
            ($bad $bad))))
        ($open (Outside open))))
     (Outside arguments)))

(= (interface:spine $f $args)
   (foldl-atom $args $f $g $x (quote (App $g $x))))

(= (interface:save-call $review $p $view $budget)
   (case $view
     (((Application $key (Call $f $early $xs) $raw (Has $checked $T))
       (Prepared $p
         (fn request
           (case request
             ((View $view)
              ((Apply $args) (interface:extend $review $view $args))
              ((Supply $args)
                (interface:save-call $review $p (interface:extend $review $view $args) $budget))
              (Run (App $review (quote (type:normal $checked))))
              ((At $target)
               (let* (((Prefix $id $call $result $proof) $p)
                      ($new (interface:receive-prefix $target $call $result $proof $budget)))
                 (interface:begin-prefix $target $call $new $xs $budget)))
              ($other (Outside request)))))))
      ((Stopped $why $rest $last)
       (Paused $why $rest (interface:save-call $review $p $last $budget)))
      ($bad $bad))))

; Reconstruct the head question from the recipient's full call.
; No function value, stamp, or claimed result by itself is evidence.
(= (interface:replay-application $m $call $article $view $budget)
   (case (scope:generalize (quote ($call $article $view)))
     (((Contextual 0 ((Call $f $early $later) $p $given))
       (case (interface:open-prefix $m (quote (Call $f $early ())) $p $budget)
         (((Prepared $checked $use)
           (case (App $use (Apply $later))
             (((Application $k $q $t $ty)
               (if (== $given (quote (Application $k $q $t $ty))) $given (Rejected application)))
              ($bad $bad))))
          ($bad $bad))))
      ((Contextual 0 $other) (Outside call))
      ($open (Outside open)))))

(= (interface:cut-request $key $call $mode)
   (case $mode
      ((Select Select)
       ((Using $names) (quote (Using $names)))
       ((Without $names) (quote (Without $names)))
       ((Replay (Prefix $id $ask $result $proof))
         (if (== $id $key)
           (if (== $ask $call)
             (case (interface:exact-cut $result)
               (((Has $term $type) (quote (Replay (Has $term $type) $proof)))
                ($bad (Outside packet))))
             (Rejected source))
           ChangedSignature))
       ($bad (Outside packet)))))

(= (interface:cut-at $m $review $key $call $full $n $k $mode $budget)
   (let* (($action (interface:cut-request $key $call $mode))
          ($found (interface:cut-proof $m $call $full $n $k $action $budget))
          ($checked (interface:derive-cut $review $key $call $full $found)))
     (case $checked
       (((Prefix $a $b $c $d)
         (case $mode
           (((Replay $given) (if (== $given $checked) $checked (Rejected readback)))
            ($other $checked))))
        ($bad $bad)))))

(= (interface:exact-cut $result)
   (case $result
      (((Has $term $type) $result)
       ((Anchored $term (Has $guard $type)) (quote (Has $term $type)))
       ($bad (Outside packet)))))

; Discover only heads actually applied before the cut. This is a
; proposal for the scoped judgment, not evidence. Supplied arguments
; and the untouched suffix do not have to be unfolded to find them.
(= (interface:early-reads (Call $f $early $later) $all)
   (let* (($defs (interface:heads $all All))
          ((Probe $head $reads) (interface:follow $defs $f $early Plain)))
     (unique-atom $reads)))

(= (interface:supply-one $defs $g $x $names $mode)
   (case $g
     (((Ref $label)
       (let $found (filter-atom $defs (Slot $k $role $T) (== $k $label))
         (case $found
           ((((Slot $k (Visible $rhs) $T))
             (interface:supply-one $defs $rhs $x (cons-atom $k $names) $mode))
            ($absent (Probe None $names))))))
      ((Ann $domain $body)
        (if (== $mode Keep) (interface:supply-one $defs $body $x $names $mode)
            (Probe None $names)))
      ($other (interface:supply-lambda $g $x $names $mode)))))

(= (interface:follow $defs $f $early $mode)
   (foldl-atom $early (Probe (Some $f) ()) $state $arg
     (case $state
       (((Probe (Some $g) $names) (interface:supply-one $defs $g $arg $names $mode))
        ($other $state)))))

(= (interface:supply-lambda $f $x $names $mode)
   (case (scope:view (Contextual 0 $f))
     (((Children ($op (Contextual 0 $A) $body))
       (if (== (scope:view $op) (Leaf Lam))
          (let $arg (if (== $mode Keep) (quote (Ann $A $x)) $x)
            (Probe (Some (tel:apply $body (cons-atom $arg ()))) $names))
          (Probe None $names)))
      ((Children ($op $body))
       (if (== (scope:view $op) (Leaf Lam))
          (Probe (Some (tel:apply $body (cons-atom $x ()))) $names)
          (Probe None $names)))
      ($bad (Probe None $names)))))

(= (interface:cut-demand $m $all $call $full $n $k $omit $budget)
   (let $open (interface:early-reads $call $all)
     (case (module:query $m (quote (type:uses $full Infer (Opening $open (Without $omit)))))
       (((Answers ((Uses $names)))
         (interface:scoped-cut $m $all $full $n $k $names New SelectShared $budget))
        ((Answers ((Residual $why $q))) (Residual $why))
        ($bad (DemandRefused $bad))))))

(= (interface:cut-proof $m $call $full $n $k $action $budget)
   (case $action
     ((Select
       (let (Answers ($all)) (module:query $m (quote (type:declarations)))
          (case $all
            (((Declarations (: Nat $builtin)) (interface:closed-cut $full $n $k SelectShared $budget))
             ($other (interface:cut-demand $m $all $call $full $n $k () $budget))))))
      ((Without $omit)
        (let (Answers ($all)) (module:query $m (quote (type:declarations)))
           (interface:cut-demand $m $all $call $full $n $k $omit $budget)))
      ((Using $names)
        (let (Answers ($all)) (module:query $m (quote (type:declarations)))
           (interface:scoped-cut $m $all $full $n $k $names New SelectShared $budget)))
      ((Replay $dst (Using $names $order $proof))
        (let (Answers ($all)) (module:query $m (quote (type:declarations)))
           (interface:scoped-cut $m $all $full $n $k $names (Pinned $order)
              (quote (Replay $dst $proof)) $budget)))
      ((Replay $dst $article) (interface:closed-cut $full $n $k $action $budget))
      ($bad $bad))))

(= (interface:closed-cut $full $n $k $action $budget)
   (case (judgment:derive ExplicitPaths (quote (specialize $full $n $k)) $action $budget)
     (((Derived ExplicitPaths (specialize $term $i $j $out $type) $article)
        (quote (Proven $out $type $article ())))
      ($bad $bad))))

(= (interface:scoped-cut $m $all $full $n $k $names $order $action $budget)
   (case (interface:chosen $m $all $full () $names $order)
     (((Chosen $used $rows)
       (case (interface:prepare $rows)
         (((Frame $env $site $domains)
            (interface:derive-under $m $full $n $k $used $rows (Frame $env $site $domains) $action $budget))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:derive-under $m $full $n $k $used $rows $frame $action $budget)
   (case (interface:wrap $frame Lam $full)
     (((Closed $value)
       (case (interface:book $m $frame All)
         (((Contextual 0 $book)
            (let $ask (quote (cutUnder $book $value $n $k))
              (case (interface:cut-article $frame $ask $action $budget)
                (((Derived ScopedEquations (cutUnder $b $v $i $j $out $type) $proof)
                  (case (interface:unpack $frame $out $type)
                    (((Has $u $T)
                       (if (== (interface:pack $frame (quote (Has $u $T))) (quote (Has $out $type)))
                           (quote (Proven $u $T (Using $used $rows $proof) $rows))
                           (Rejected readback)))
                     ($bad $bad))))
                 ($bad $bad)))))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:cut-article $frame $ask $action $budget)
   (case $action
     ((SelectShared (judgment:derive ScopedEquations $ask SelectShared $budget))
      ((Replay $dst $proof)
        (case (interface:pack $frame $dst)
          (((Has $u $T)
             (judgment:derive ScopedEquations $ask (quote (Replay (Has $u $T) $proof)) $budget))
           ($bad (Rejected target)))))
      ($bad (Outside packet)))))

(= (interface:anchor $review $key $call $full $out $type $article $slots)
   (let (Call $f $early $later) $call
     (case (interface:follow $slots $f $early Keep)
       (((Probe (Some $head) $names)
         (let $guard (interface:spine $head $later)
           (interface:confirm-prefix $review $key $call $full $out $type $article $guard)))
        ($bad (Outside prefix))))))

; Substitution into a checked pair can lose the dependency of its
; second field. Recover the *written* telescope at the cut, not the
; normalized result of applying the remaining arguments.
(= (interface:at-boundary $review $key $call $slots)
   (case $call
     (((Call (Ref $name) $early $later)
       (let $defs (filter-atom $slots (Slot $k $role $T) (== $name $k))
         (case $defs
           ((((Slot $k (Visible $body) $T))
             (case (interface:at $review $key (quote (Has $body $T)) $early)
               (((Has $value $domain)
                 (case (interface:follow $slots (quote (Ref $name)) $early Plain)
                   (((Probe (Some $op) $reads)
                     (let $start (quote (Ann $domain $op))
                       (Guard (interface:spine $start $later))))
                    ($bad Absent))))
                ($bad Absent))))
            ($bad Absent)))))
      ($other Absent))))

(= (interface:confirm-prefix $review $key $call $full $out $type $article $guard)
     (case (App $review (quote (type:equal $type $full $guard)))
       (((Judged $id $ask (Equal $T))
         (if (== $id $key)
             (quote (Prefix $key $call (Anchored $out (Has $guard $type)) $article))
             ChangedSignature))
        ($bad (TargetRefused $bad)))))

(= (interface:derive-cut $review $key $call $full $found)
   (case $found
     (((Proven $out $type $article $slots)
       (case (App $review (quote (type:equal $type $full $out)))
         (((Judged $id $q (Equal $T))
           (if (== $key $id)
             (quote (Prefix $key $call (Has $out $type) $article))
             ChangedSignature))
          ((Judged $id $q (Residual domain-required $ask))
           (if (== $id $key)
             (interface:anchor $review $key $call $full $out $type $article $slots)
             ChangedSignature))
          ((Judged $id $q (Rejected type-mismatch $ask))
           (if (== $id $key)
             (case (interface:at-boundary $review $key $call $slots)
               (((Guard $guard)
                 (interface:confirm-prefix $review $key $call $full $out $type $article $guard))
                ($bad (quote (TargetRefused (Judged $id $q (Rejected type-mismatch $ask)))))))
             ChangedSignature))
          ($bad (TargetRefused $bad)))))
      ($bad $bad))))
