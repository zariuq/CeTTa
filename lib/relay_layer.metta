; One outer constructor step. The receiving module supplies the
; declaration frame and equations; the article contains neither a
; permission to install them nor a claim about a normal form.
!(import! &self theory)
!(import! &self principle)
!(import-as! &self mathematics math)
!(import-as! &self equations eqs)
!(import! &self family-equations (tel:apply tel:fresh tel:pack tel:fill tel:head tel:args tel:app))

(= (interface:layer $m $term $budget)
   (interface:layer-request $m $term Select $budget))
(= (interface:layer $m $term (Using $names) $budget)
   (interface:layer-request $m $term (quote (Using $names)) $budget))
(= (interface:replay-layer $m $term $record $budget)
   (interface:layer-request $m $term (quote (Replay $record)) $budget))

; A new stamp is only a proposal. Both ends reconstruct the judgment.
(= (interface:carry-layer $origin $target $term $record $budget)
   (case (interface:replay-layer $origin $term $record $budget)
     (((Layer $id $call $T $out $proof)
        (case (math:stamp $target)
          (((Signature $now)
            (interface:replay-layer $target $call (quote (Layer $now $call $T $out $proof)) $budget))
           ($bad (TargetRefused $bad)))))
      ($bad (OriginRefused $bad)))))

(= (interface:layer-request $m $term $mode $budget)
   (case (scope:generalize (quote ($term $mode)))
     (((Contextual 0 ($input $action))
       (let $review (math:reviewer $m)
         (case (App $review (quote (type:infer $input)))
           (((Judged $key $ask (Typed $type))
             (case (interface:layer-query $key $input $type $action)
               ((Ready (interface:layer-frame $m $review $key $input $type $action $budget))
                ($bad $bad))))
            ($bad (SourceRefused $bad))))))
      ($open (Outside open)))))

(= (interface:layer-query $key $input $type $action)
   (case $action
     ((Select Ready)
      ((Using $names) Ready)
      ((Replay (Layer $stamp $src $T $out $proof))
       (if (== $stamp $key)
         (if (and (== $input $src) (== $T $type)) Ready (Rejected source))
         ChangedSignature))
      ($bad (Outside packet)))))

(= (interface:layer-frame $m $review $key $input $type $action $budget)
   (let (Answers ($all)) (module:query $m (quote (type:declarations)))
     (case $action
       (((Using $names)
          (interface:using-layer $m $review $key $input $type $all $names New Select $budget))
        ((Replay (Layer $stamp $src $T $out (Using $names $order $proof)))
          (interface:using-layer $m $review $key $input $type $all $names $order
            (quote (Replay (Layer $stamp $src $T $out $proof))) $budget))
        ($ordinary
          (case (interface:select $m $all $input $type All SelectAll)
            (((Slots $rows)
              (interface:layer-at $m $review $key $input $type $action $budget
                (interface:prepare $rows)))
             ($bad $bad))))))))

; Inside this article a definition not selected for unfolding is a
; parameter. The module stamp still records its actual declaration.
(= (interface:parameters-only $slots)
   (map-atom $slots $slot
     (case $slot
       (((Slot $key Definition $T) (quote (Slot $key Opaque $T)))
        ($other $slot)))))

; A selection fixes which bodies are usable, not which parameters or
; domains have to be kept. Compute those afresh from this module.
(= (interface:chosen $m $all $input $type $names $request)
   (if (== (get-metatype $names) Expression)
     (case (interface:select $m $all $input $type (quote (Uses $names)) SelectAll)
       (((Slots $slots)
         (let* (($base (interface:parameters-only $slots))
                ($used (sort-atom $names)))
           (if (interface:exact-names $base $names)
             (case $request
               ((New (Chosen $used $base))
                ((Pinned $order)
                  (if (and (== $used $names) (== (interface:order $base $order) $order))
                      (Chosen $used $order) (Rejected interface)))
                ($bad (Outside packet))))
             (Outside definitions))))
        ($bad $bad)))
     (Outside definitions)))

(= (interface:using-layer $m $review $key $input $type $all $names $order $mode $budget)
   (let $request (if (== $mode Select) New (Pinned $order))
     (case (interface:chosen $m $all $input $type $names $request)
       (((Chosen $used $rows)
         (case (interface:layer-at $m $review $key $input $type $mode $budget
                 (interface:prepare $rows))
           (((Layer $id $call $T $out $proof)
              (quote (Layer $id $call $T $out (Using $used $rows $proof))))
            ($bad $bad))))
        ($bad $bad)))))

(= (interface:layer-at $m $review $key $input $type $mode $budget $frame)
   (case $frame
     (((Frame $env $site $domains)
       (case (interface:wrap $frame Lam $input)
         (((Closed $value)
            (case (interface:book $m $frame All)
              (((Contextual 0 $book)
                (interface:read-layer $review $key $input $type $mode $frame
                  (interface:ask-layer $mode $frame $book $value $budget)))
               ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (interface:ask-layer $mode $frame $book $value $budget)
   (case $mode
     ((Select (theory:select-shared ScopedEquations (quote (layer $book $value)) $budget))
      ((Replay (Layer $stamp $src $T $out $proof))
        (case (interface:wrap $frame Lam $out)
          (((Closed $target)
            (let $full (quote (layer $book $value $target))
              (case (theory:replay ScopedEquations $full $proof $budget)
                (((Checked ScopedEquations) (quote (Derived ScopedEquations $full $proof)))
                 ($bad $bad)))))
           ($bad (Rejected target)))))
      ($bad (Outside packet)))))

(= (interface:read-layer $review $key $input $type $mode $frame $answer)
   (case $answer
     (((Derived ScopedEquations (layer $book $value $target) $article)
       (let (Frame $env $site $domains) $frame
         (case (interface:peel $frame Lam $target)
           (((Contextual $n $body)
             (case (interface:restore $env (eqs:root) (Contextual $n $body) ())
               (((Contextual 0 $out)
                 (let $record (quote (Layer $key $input $type $out $article))
                    (if (and (== (interface:wrap $frame Lam $out) (quote (Closed $target)))
                             (or (== $mode Select) (== $mode (quote (Replay $record)))))
                        (interface:layer-equal $review $key $input $type $out $record)
                        (Rejected readback))))
                ($bad (Rejected scope)))))
            ($bad (Rejected interface))))))
      ($bad $bad))))

(= (interface:layer-equal $review $key $input $type $out $record)
   (case (App $review (quote (type:equal $type $input $out)))
     (((Judged $id $ask (Equal $T)) (if (== $id $key) $record ChangedSignature))
      ($bad (TargetRefused $bad)))))

(= (interface:peel-slots $n $site)
   (if (== $n 0) $site
      (case (scope:view $site)
        (((Children ($op $body))
           (if (== (scope:view $op) (Leaf Lam))
               (interface:peel-slots (- $n 1) $body) InvalidBinder))
         ((Children ($op $domain $body))
           (if (== (scope:view $op) (Leaf Lam))
               (interface:peel-slots (- $n 1) $body) InvalidBinder))
         ($other InvalidBinder)))))

; Restore the operation under the original method binders, once.
; Only the self argument has been removed. The parameters, motive and
; methods may now be filled from different versions of the client.
(= (interface:template $slot $prefix (Law $label $n $rule $claim))
   (let* (($open (interface:peel-slots 1 (Contextual 0 $rule)))
          ($named (interface:restore (cons-atom $slot ()) (eqs:root) $open ()))
          ($fields (- (- $n 1) $prefix)))
     (case (interface:peel-slots $prefix $named)
       (((Contextual $k $body)
         (let $packed (tel:pack (Contextual $k $body)) (quote (Template $label $fields $packed))))
        ($bad InvalidBinder)))))

(= (interface:pending-row $args (Template $label $fields $prefix))
   (case (scope:generalize (tel:fill $prefix (cons-atom Slots $args)))
     (((Contextual 0 $tail)
       (case (interface:peel-slots $fields (Contextual 0 $tail))
         (((Contextual $k $body) (quote (Arm $label (Contextual $k $body))))
          ($bad InvalidBinder))))
      ($escaped InvalidScope))))

(= (interface:prepare-layer $m $header $level)
   (interface:open-layer $m $header $level Once))

(= (interface:retain-layer $m $header $level)
   (interface:open-layer $m $header $level New))

(= (interface:open-layer $m $header $level $prior)
   (case (scope:generalize (quote ($header $level)))
     (((Contextual 0 ((IndG $name $params $P $cases $indices) $l))
       (if (interface:section $indices Indices)
           (interface:prepare-call $m $name $params $P $cases $indices $l $prior)
           (Outside header)))
      ((Contextual 0 ((IndG $name $params $P $cases) $l))
       (interface:prepare-call $m $name $params $P $cases Later $l $prior))
      ($bad (Outside header)))))

(= (interface:section $xs $tag)
   (if (== (get-metatype $xs) Expression)
      (if (== $xs ()) False (== (car-atom $xs) $tag))
      False))

(= (interface:prepare-call $m $name $params $P $cases $indices $level $prior)
   (if (and (theory:budget $level)
            (and (interface:section $params Params) (interface:section $cases Cases)))
     (let $methods (cdr-atom $cases)
       (if (foldl-atom $methods True $ok $row
             (case $row (((Case $label $body) $ok) ($bad False))))
         (let* (($labels (map-atom $methods (Case $label $body) $label))
                ($arms (map-atom $methods (Case $label $body) $body))
                ($xs (cdr-atom $params))
                ($args (eqs:append $xs (cons-atom $P $arms)))
                ($head (quote (IndG $name $params $P $cases))))
           (interface:load-methods $m $head $args $indices $level $labels $prior))
         (Outside cases)))
     (Outside header)))

; Constructor declaration order can change independently of the
; written method order. Keep the latter in the compilation key.
(= (interface:load-methods $m $head $args $indices $level $labels $prior)
   (let (IndG $name $params $P $cases) $head
     (case (module:query $m (quote (type:induction $name)))
       (((Answers ((Induction $F (Inductive $p $kind $constructors))))
         (if (== $p (size-atom (cdr-atom $params)))
           (let* (($rows (sort-atom (cdr-atom $constructors)))
                  ($basis (quote (Basis $F $p $kind $rows $level $labels)))
                  ($request (quote (Request $basis $head $args $indices))))
             (case $prior
               (((Saved $old $previous $operation $templates $arms)
                 (if (== $old $basis)
                   (interface:recheck (math:reviewer $m) $request $operation $templates
                     (if (== $head $previous) (Keep $arms) Rebind))
                   (interface:build $m $request Rebuilt)))
                ($mode (interface:build $m $request $mode)))))
           (HeaderRefused layout)))
        ($bad (HeaderRefused (Outside family)))))))

(= (interface:build $m $request $mode)
   (let (Request (Basis $F $p $kind $rows $level $labels) $head $args $indices) $request
     (let $op (principle:compile $m $F $level $labels All)
       (case $op
         (((Operation $layout (Has $term $T) $rules)
            (let* (((Layout $count $order $n $l) $layout)
                   ($slot (quote (Slot (Eliminate $F $labels) $layout $T)))
                   ($prefix (+ (size-atom $args) $n))
                   ($templates (map-atom $rules $law (interface:template $slot $prefix $law))))
              (interface:specialize (math:reviewer $m) $request $op $templates $mode)))
          ($bad (HeaderRefused $bad)))))))

; The saved equations are questions, not previously accepted
; verdicts. Ask them at this module even when the code is unchanged.
(= (interface:recheck $review $request $op $templates $reuse)
   (let (Operation $layout (Has $term $T) $rules) $op
     (case (App $review (quote (type:check $term $T)))
       (((Judged $key $goal (Checked $type))
         (case (foldl-atom $rules Ready $state (Law $label $n $rule $claim)
                 (case $state
                   ((Ready
                      (case (App $review $claim)
                        (((Judged $id $ask (Equal $U))
                           (if (== $id $key) Ready ChangedSignature))
                         ($bad (LawRefused $label $bad)))))
                    ($bad $state))))
           ((Ready (interface:specialize $review $request $op $templates $reuse))
            ($bad $bad))))
        ($bad (PrincipleRefused $bad))))))

; The operation application and the typed domain belong to this
; receiver. Reuse its predecessor's arms only for identical arguments.
(= (interface:specialize $review $request $op $templates $mode)
   (let* (((Request $basis $head $args $indices) $request)
          ((Operation (Layout $count $order $n $l) (Has $term $T) $rules) $op)
          ($call (foldl-atom $args (quote (Ann $T $term)) $f $x (quote (App $f $x)))))
     (case (App $review (quote (type:infer $call)))
       (((Judged $key $goal (Typed $type))
         (let $arms (case $mode
              (((Keep $saved) $saved)
               ($other (let $known (eqs:append $args (tel:fresh $n))
                          (map-atom $templates $row (interface:pending-row $known $row))))))
           (if (foldl-atom $arms True $ok $arm (case $arm (((Arm $tag $code) $ok) ($other False))))
             (interface:finish-layer $l $mode $basis $head $op $templates $arms
               (if (== $indices Later)
                   (Family (quote (Methods $key $head $type $arms))
                      (fn indices (interface:at-indices $review $key $head $call $n $arms indices)))
                   (interface:at-indices $review $key $head $call $n $arms $indices)))
             (Outside template))))
        ($bad (OperationRefused $bad))))))

; Only this closure retains compiled code. An inspectable plan
; passed back as a command cannot install a rule or certify a step.
(= (interface:finish-layer $l $mode $basis $head $op $templates $arms $result)
   (if (or (== $mode Once)
           (not (case $result (((Prepared $plan $f) True) ((Family $plan $f) True) ($bad False)))))
       $result
       (let* (($how (case $mode (((Keep $saved) Reused) (Rebind Rebound) (New Built) ($x $x))))
              ($history (quote (Saved $basis $head $op $templates $arms))))
         (Retained $how $result
           (fn change
             (case change
               (((At $m $new) (interface:open-layer $m $new $l $history))
                ($bad (Outside revision)))))))))

; Check the whole eliminator at a fresh subject at the requested
; indices. The family of methods does not store a previous index test.
(= (interface:at-indices $review $key (IndG $name $params $P $cases) $op $n $arms $indices)
   (if (and (interface:section $indices Indices) (theory:closed $indices))
     (let $is (cdr-atom $indices)
       (if (== (size-atom $is) $n)
         (let* (($head (quote (IndG $name $params $P $cases $indices)))
                ($domain (tel:app $name (eqs:append (cdr-atom $params) $is)))
                ($lambda (quote (fn value $domain (IndG $name $params $P $cases $indices value))))
                ($call (foldl-atom $is $op $f $x (quote (App $f $x)))))
           (case (App $review (quote (type:infer $lambda)))
             (((Judged $id $goal (Typed $T))
               (case (App $review (quote (type:equal $T $lambda $call)))
                 (((Judged $k $ask (Equal $U))
                   (if (and (== $k $key) (== $id $key))
                      (Prepared (quote (Dispatch $key $head $T $arms))
                         (fn subject (interface:fire $review $key $head $arms subject)))
                      ChangedSignature))
                  ($bad (OperationRefused $bad)))))
              ($bad (HeaderRefused $bad)))))
         (Outside arity)))
     (Outside indices)))

(= (interface:fire $review $key $head $arms $subject)
   (case (scope:generalize $subject)
     (((Contextual 0 $v)
       (let* (($input (eqs:append $head (cons-atom $v ())))
              ($tag (tel:head $v)) ($args (tel:args $v)))
         (case (App $review (quote (type:infer $input)))
           (((Judged $id $ask (Typed $T))
             (if (== $id $key)
               (case (filter-atom $arms (Arm $label $body) (== $label $tag))
                 ((((Arm $label (Contextual $n $rule)))
                   (if (== (size-atom $args) $n)
                     (interface:result-layer $review $key $input $T
                        (tel:apply (Contextual $n $rule) $args))
                     (Outside arity)))
                  ($other (NoHead $key $input $T))))
               ChangedSignature))
            ($bad (SourceRefused $bad))))))
      ($open (Outside open)))))

; Only the index arguments can be joined by conversion. Compare
; their family applications at the declared sort, after checking the
; complete input. Agreement of final answers would be too weak.
(= (interface:indices-agree $review $key
       (IndG $family $params $P $cases $indices $v) $left)
   (case $left
     (((IndG $f $ps $m $cs $js $w)
       (if (== (quote ($f $ps $m $cs $w)) (quote ($family $params $P $cases $v)))
         (let* (($xs (cdr-atom $params))
                ($from (tel:app $family (eqs:append $xs (cdr-atom $indices))))
                ($to (tel:app $family (eqs:append $xs (cdr-atom $js)))))
           (case (App $review (quote (type:infer $from)))
             (((Judged $id $ask (Typed $sort))
                (case (App $review (quote (type:equal $sort $from $to)))
                  (((Judged $k $request (Equal $type)) (and (== $id $key) (== $k $key)))
                   ($bad False))))
              ($bad False))))
         False))
      ($bad False))))

(= (interface:result-layer $review $key $input $T $result)
   (case $result
     (((Pair $left $out)
        (if (if (== $left $input) True (interface:indices-agree $review $key $input $left))
            (interface:layer-equal $review $key $input $T $out (quote (Step $key $input $T $out)))
            (Rejected indices)))
      ($bad (Rejected template)))))

; A syntactic observation of a method application. Open the supplied
; lambda prefix, leaving a returned function and all child calls alone.
; This does not check a receiver, a signature or a proof.
(= (interface:method-body $application)
   (case (scope:generalize $application)
     (((Contextual 0 $term) (interface:operands $term ()))
      ($bad (Outside open)))))

(= (interface:operands $term $args)
   (case $term
     (((App $f $x) (interface:operands $f (cons-atom $x $args)))
      ($head
        (case (interface:peel-slots (size-atom $args) (Contextual 0 $head))
          (((Contextual $n $body) (tel:apply (Contextual $n $body) $args))
           ($bad (Outside method))))))))
