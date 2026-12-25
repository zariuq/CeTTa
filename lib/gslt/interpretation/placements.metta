; Run a scheduled call at every descendant of an authored position.
; A field is located in the current whole term each time it is visited.
; The proof at that field is closed over an explicit list of typed free
; names. The receiving proof therefore uses the caller's actual binders.
;
;   (schedule BOUNDARY
;     (under-call (at I ...) (opening ((Free SORT) NAME) ...)
;                 (order (at J ...) ...) OPEN-CLAIM LOCAL-SCHEDULE))
;
; A choice of order never grants access to a field. Each access uses
; the site's context declarations and its current occupants.

; A name for an opened port must be absent from the closed environments.
; Inspect typed free nodes. A string label with the same spelling as a
; variable is deliberately irrelevant.
(= (placement:fresh $name $term)
   (case $term
     ((((Free $_) $id) (not (== $id $name)))
      ($_2 (if (== (get-metatype $term) Expression)
              (placement:clear $name (gslt:tuple-list $term)) True)))))

(= (placement:clear $name LNil) True)
(= (placement:clear $name (LCons $v $rest))
   (and (placement:fresh $name $v) (placement:clear $name $rest)))

(= (placement:opening LNil $map $ambient $used) (Ok LNil))
(= (placement:opening (LCons $term $rest) $map $ambient $used)
   (case $term
     ((((Free $s) $name)
       (if (and (== (get-type $name) String)
                (and (not (gslt:member $name $used)) (placement:fresh $name $ambient)))
           (case (placement:opening $rest $map $ambient (LCons $name $used))
             (((Ok $images) (Ok (LCons ((Free (gslt:stage-sort $map $s)) $name) $images)))
              ($bad $bad)))
           (gslt:refused "the opening needs distinct fresh names" $name)))
      ($_ (gslt:refused "each opening needs one typed free name" $term)))))

(= (placement:domains LNil) LNil)
(= (placement:domains (LCons ((Free $s) $_) $rest))
   (LCons $s (placement:domains $rest)))

(= (placement:ports LNil) LNil)
(= (placement:ports (LCons (frame-site $_ $_2 $_3 $_4 $kind) $rest))
   (let $tail (placement:ports $rest)
     (case $kind
       (((BinderField $type $_5) (LCons $type $tail))
        ($_6 $tail)))))

; The local claim is already checked at empty scope. All its indices
; refer to local binders. Replace only the named free nodes, counting
; the binders inside the claim before selecting a caller index.
(= (placement:bind LNil $depth $term) $term)
(= (placement:bind (LCons $first $rest) $depth $term)
   (let $names (LCons $first $rest)
     (case $term
       ((((Free $_) $_2)
         (case (gslt:index-of $term $names 0)
           (((some $i) (gslt:bound-index-atom (+ $depth (- (gslt:length $rest) $i))))
            (none $term))))
        ($_3 (case (gslt:binder-form $term)
             (((some (Binder $head $_4 $body))
               (gslt:prepend-field $head (gslt:prepend-field (placement:bind $names (+ $depth 1) $body) ())))
              (none (if (== (get-metatype $term) Expression)
                        (map-atom $term $item (placement:bind $names $depth $item))
                        $term)))))))))

; A local premise with its own scope gains the additional outer sorts.
; Ground relation rows stay ground. A quantified premise keeps every
; child and its position, including repeated uses of one value.
(= (placement:condition $sorts $proof)
   (case $proof
     (((matched $selection $body) (matched $selection (placement:condition $sorts $body)))
      ((scope $_ $_2) (gslt:close-premise $sorts $proof))
      ((compatible $_13) (gslt:close-premise $sorts $proof))
      ((step $_3 $_4 $_5 $_6) (gslt:close-premise $sorts $proof))
      ((prove $_7 $_8 $_9 $_10 $_11) (gslt:close-premise $sorts $proof))
      ($_12 (if (gslt:map-section each-proof $proof)
              (placement:conditions each-proof $sorts $proof)
              (if (gslt:map-section premises $proof)
                  (placement:conditions premises $sorts $proof)
                  $proof))))))

(= (placement:conditions $kind $sorts $claims)
   (let $fields (cdr-atom $claims)
     (gslt:prepend-field $kind (map-atom $fields $item (placement:condition $sorts $item)))))

(= (placement:edge $sorts $edge)
   (case $edge
     (((symmetry $term $inner) (symmetry $term (placement:edge $sorts $inner)))
      (($action $chosen $at $result $premises)
       (gslt:prepend-field $action ($chosen $at $result (placement:conditions premises $sorts $premises))))
      ($_ $edge))))

(= (placement:place $names $frames $at $outer (prove $s $x $op $y $w))
   (let* (($sorts (placement:domains $names))
          ($steps (cdr-atom $w))
          ($expanded (map-atom $steps $item (placement:edge $sorts $item)))
          ($proof (prove $s $x $op $y (cons-atom witness $expanded))))
     (gslt:lift-path-segment $frames $at $outer $proof)))

(= (placement:lift $names $here $port $outer $claim)
   (let $path (gslt:receipt-fields at $port)
     (case (gslt:equation-place $here $path 0 LNil)
       (((EquationPlace $subject $depth $frames)
         (if (== $depth (gslt:length $names))
             (case (placement:bind $names 0 $claim)
               (((prove $s $x $op $y $w)
                 (if (gslt:alpha-eq $subject $x)
                     (Ok (gslt:fill-equation-place $frames $y)
                       (placement:place $names $frames $path $outer (prove $s $x $op $y $w)))
                     (gslt:refused "the call starts at another occupant" ($port $subject $x))))
                ($_ (gslt:refused "expected a local proof" $claim))))
             (gslt:refused "the opening has a different number of binders" ($depth $names))))
        ($bad $bad)))))

; Resolve the selected site before inspecting or changing the occupant.
; The opened names and the context derivation must specify the same
; sorts in the same order.
(= (placement:position $frames $subject $port $permissions $role $names)
   (if (gslt:map-section at $port)
       (case (schedule:position $frames $subject $port $permissions $role)
         (((Ok (place $at $route))
           (let $types (placement:ports (gslt:receipt-fields contexts $route))
             (if (gslt:alpha-eq $types (placement:domains $names))
                 (Ok (place $at $route))
                 (gslt:refused "the opening does not match the selected ports" ($types $names)))))
          ($bad $bad)))
       (gslt:refused "expected an address beginning with at" $port)))

; The same local path starts at every image of the hole. Pop one
; commitment from the requested address. A second use cannot pop
; a commitment from the first position even if the occupants agree.
(= (placement:begin LNil $path) LNil)
(= (placement:begin (LCons $port $rest) $path)
   (LCons (AtCopy (gslt:image-call-address $port) 0 $path) (placement:begin $rest $path)))

(= (placement:pop $port LNil)
   (gslt:refused "the selected address has no unspent call" $port))
(= (placement:pop $port (LCons (AtCopy $at $phase (LCons $step $steps)) $rest))
   (if (== $port $at)
       (let $next (if (== $steps LNil) $rest
                        (LCons (AtCopy $at (+ $phase 1) $steps) $rest))
         (Ok $phase $step $next))
       (case (placement:pop $port $rest)
         (((Ok $n $call $tail)
           (Ok $n $call (LCons (AtCopy $at $phase (LCons $step $steps)) $tail)))
          ($bad $bad)))))

(= (placement:run (Board $frames $permissions $names $outer $end)
      $here $i LNil $left)
   (if (== $left LNil)
       (if (gslt:alpha-eq $here $end) (Ok LNil LNil)
           (gslt:refused "the complete placement missed the mapped finish" ($here $end)))
       (gslt:refused "the order leaves unvisited copies" $left)))

(= (placement:run (Board $frames $permissions $names $outer $end)
      $here $i (LCons $at $order) $left)
   (case (placement:pop $at $left)
     (((Ok $phase $step $rest)
       (case (placement:position $frames $here $at $permissions $i $names)
         (((Ok $site)
           (case (placement:lift $names $here $at $outer $step)
             (((Ok $next $full)
               (case (placement:run (Board $frames $permissions $names $outer $end)
                       $next (+ $i 1) $order $rest)
                 (((Ok $proofs $log)
                   (Ok (LCons $full $proofs) (LCons (visit $i $phase $site) $log)))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; A submitted record supplies the local proof too. Replaying a receipt
; does not run a fresh search for the policy to put into the copies.
(= (placement:local-request produce) (Ok produce))
(= (placement:local-request (verify $record))
   (case $record
     (((Scheduled (placed $_ $_2 $_3 (Scheduled $origin $steps) $_4 $_5) $_6)
       (Ok (verify (Scheduled $origin $steps))))
      ($_7 (gslt:refused "the placement needs its original local receipt" $record)))))

(= (placement:local $env $before $view $inner $plan $request)
   (if (gslt:map-section schedule $plan)
       (case (gslt:receipt-fields schedule $plan)
         (((LCons $syntax (LCons $first $more))
           (let (Environment $from $to $_ $_2 $_3 $_4) $env
             (case (schedule:plan $from $to $syntax)
               (((Ok $boundary)
                 (case (placement:local-request $request)
                   (((Ok $goal)
                     (case (schedule:run $env $before $boundary $view $inner (LCons $first $more) $goal)
                       (((schedule-checked) (let (verify $record) $goal (Ok $record)))
                        ((Scheduled $origin $proof) (Ok (Scheduled $origin $proof)))
                        ($bad $bad))))
                    ($bad $bad))))
                ($bad $bad)))))
          ($_5 (gslt:refused "a local schedule needs a boundary and a call" $plan))))
       (gslt:refused "expected a local schedule" $plan)))

; The receiver sees the whole path and checks it against its own
; environment. Keep the two citation graphs, the input permissions,
; the local receipt and the ordered visits in the record.
(= (placement:publish $request $output $path $stamp $inner $visits)
   (let* (((AtTarget $program $view $tr $profile) $output)
          ((Origin $site $opening $input) $stamp))
     (case (schedule:as-written $request $path)
       (((Ok $given)
         (case (schedule:attest target $program $given $view $tr $profile)
           (((Ok $checked)
             (schedule:verdict $request
               (placed $site $opening $input $inner (schedule:tuple visits $visits) $checked)
               $path))
            ($bad $bad))))
        ($bad $bad)))))

(= (placement:all $request $output $point $stamp $inner $permissions $order $images $steps)
   (let* (((Outside $frames $names $s $x $y) $point)
          ($board (Board $frames $permissions $names $s $y)))
     (if (or (== $images LNil) (== $steps LNil))
         (gslt:refused "a placement needs a live position and a local path" $images)
         (case (placement:run $board $x 0 $order (placement:begin $images $steps))
           (((Ok $path $visits)
             (placement:publish $request $output (prove $s $x ~>* $y (schedule:tuple witness $path))
               $stamp $inner $visits))
            ($bad $bad))))))

(= (placement:copies $job $stamp $inner $local $targetNames)
   (let* (((Placement $request $env $before $boundary $view $claim $at $opening $order $permissions) $job)
          ((Environment $from (MapTheory $targetLang $_) $sr $tr $target $profile) $env)
          ((prove $s $x ~> $y $_2) $claim)
          ((prove $innerSort $start ~> $finish $_3) $local)
          ((Scheduled $_4 (prove $u $a ~>* $b $w)) $inner)
          ((Catalog $_5 $frames) (schedule:catalog $targetLang))
          ($output (AtTarget $target $view $tr $profile)))
     (case (schedule:ends $boundary $start $finish $profile)
       (((Ok $left $right)
         (if (gslt:alpha-eq ((gslt:stage-sort $boundary $innerSort) $left $right) ($u $a $b))
             (case (schedule:ends $boundary $x $y $profile)
               (((Ok $first $last)
                 (case (gslt:image-places $boundary $x 0 (gslt:receipt-fields at $at) $profile)
                   (((Ok $images)
                     (placement:all $request $output
                       (Outside $frames $targetNames (gslt:stage-sort $boundary $s) $first $last)
                       $stamp $inner $permissions $order $images (gslt:receipt-fields witness $w)))
                    ($bad $bad))))
                ($bad $bad)))
             (gslt:refused "the local and enclosing interpretations disagree" ($a $b $left $right))))
        ($bad $bad)))))

; Compare the proof reconstructed from the open call with the submitted
; source. The chosen rule, its address and its ordered child proofs
; matter even when the two conclusions are identical.
(= (placement:compare $job $local $plan $source $site $targetNames)
   (let* (((Placement $request $env $before $boundary $view $claim $at $opening $order $permissions) $job)
          ((Environment $_ $_2 $sr $_3 $_4 $profile) $env)
          ((prove $s $x ~> $y $_5) $claim))
     (case (placement:lift (gslt:receipt-fields opening $opening) $x $at $s $local)
       (((Ok $end $reconstructed)
         (case (schedule:attest source $before $reconstructed $view $sr $profile)
           (((Ok $rebuilt)
             (if (gslt:alpha-eq $source $rebuilt)
                 (case (placement:local $env $before $view $local $plan $request)
                   (((Ok $inner)
                     (placement:copies $job (Origin $site $opening $source) $inner $local $targetNames))
                    ($bad $bad)))
                 (gslt:refused "the local call closes to a different source proof" $reconstructed)))
            ($bad $bad))))
        ($bad $bad)))))

(= (placement:inputs $job $raw $plan)
   (let* (((Placement $request $env $before $boundary $view $claim $at $opening $order $permissions) $job)
          ((Environment (MapReading (MapTheory $lang $_) $_2) $_3 $sr $tr $_4 $profile) $env)
          ((Catalog $_5 $frames) (schedule:catalog $lang))
          ((prove $s $x ~> $y $_6) $claim)
          ($names (gslt:receipt-fields opening $opening)))
     (case (placement:opening $names $boundary ($claim $sr $tr) LNil)
       (((Ok $mapped)
         (case (placement:position $frames $x $at $permissions source $names)
           (((Ok $site)
             (case (schedule:attest source $before $claim $view $sr $profile)
               (((Ok $input)
                 (case (schedule:read source $before $raw $profile)
                   (((Ok $reading)
                     (placement:compare $job (schedule:project LNil $reading) $plan $input $site $mapped))
                    ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (placement:prepare $env $before $boundary $view $claim $control $request $permissions)
   (case (Pair $claim $control)
     (((Pair (prove $s $x ~> $y $w)
         (under-call $at $opening $visits $input $plan))
       (if (and (gslt:map-section opening $opening) (gslt:map-section order $visits))
           (let* (($order (gslt:receipt-fields order $visits))
                  ($roles (LCons source (gslt:range-from 0 (gslt:length $order)))))
             (case (schedule:valid-at permissions $permissions $roles 0 LNil)
               (((Ok)
                 (placement:inputs (Placement $request $env $before $boundary $view $claim $at $opening
                                     $order $permissions) $input $plan))
                ($bad $bad))))
           (gslt:refused "expected an opening and a visit order" $control)))
      ($_ (gslt:refused "expected one source step and an under-call schedule" $control)))))
