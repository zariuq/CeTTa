; Move a signed modal answer along a checked route.
; gslt:transport-transform-modal ROUTE FRAMES ENDPOINT FORMULA RECEIPT LIBRARY WORK
;
; A visit compiles each arrow once. Terms in the question and proof
; edges travel by that same action. The receiver checks the resulting
; evidence, including coverage at just the sites where it was used.
!(import! &self "tcalc_gslt_ind.metta")
!(import! &self "tcalc_gslt_modal.metta")

(= (modal:route $program LNil $library $profile) (Ok $program LNil))
(= (modal:route (StageProgram $stage $source $program) (LCons $hop $rest) $library $profile)
   (case (gslt:route-arrow $stage $hop $library)
     (((Ok $next $arrow)
       (case (gslt:checked-probe-action (StageProgram $stage $source $program) $next $arrow $library $profile)
         (((Ok $map $to $action)
           (case (modal:route $to $rest $library $profile)
             (((Ok $tip $tail)
               (Ok $tip (if (ind:identity-map $stage $next $arrow) $tail
                            (LCons (Move $map $to $action) $tail))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (modal:point LNil $x $profile) (Ok $x))
(= (modal:point (LCons (Move $map $to $_) $rest) (point $s $x) $profile)
   (case (gslt:carry-probe-point $map $s $x $to $profile)
     (((Ok (StagePoint $_ (Object $t) $y)) (modal:point $rest (point $t $y) $profile))
      ($bad $bad))))

; Include literals on both sides of a choice, even when only one side
; supplied evidence. The entire question must have a receiving reading.
(= (modal:code $moves $code $profile)
   (case $code
     (((MIs $point) (modal:unary MIs (modal:point $moves $point $profile)))
      ((MBinary $stop $p $q) (modal:binary $stop (modal:code $moves $p $profile)
                                               (modal:code $moves $q $profile)))
      (($op $p) (modal:unary $op (modal:code $moves $p $profile)))
      ($constant (Ok $constant)))))

(= (modal:claim LNil $kind $claim $profile) (Ok $claim))
(= (modal:claim (LCons (Move $_ $_ (Action $map $in $out)) $tail) $kind $claim $profile)
   (case (ind:proof-image $kind $map $in $out $claim $profile)
     (((Transported $image) (modal:claim $tail $kind $image $profile))
      ($bad $bad))))

; A path with zero or several proper actions cannot stand for a
; witness of a diamond, even if it reaches exactly the right endpoint.
(= (modal:single $claim)
   (case $claim
     (((prove $s $x ~> $y $w) (Ok $claim))
      ($path (gslt:one-step-image $path)))))

(= (modal:step (Across $frames $moves $profile) $claim)
   (case (modal:claim $moves path (view:wrap $frames ~> $claim) $profile)
     (((Ok (compatible $image)) (modal:single (view:segments read $image)))
      ((Ok $image) (modal:single $image))
      ($bad $bad))))

(= (modal:after (prove $types $_ ~> $y $_))
   (point (gslt:reached-sort $types) $y))

; A negative literal may change its reason when two sorts are
; identified. The proposed reason is checked against the new points.
; Equal points use the canonical constant proof after identification.
(= (modal:literal-image (Across $_ $moves $profile) (point $s $x) (point $t $y)
                       (point $_ $a) (point $u $b) $proof)
   (case $proof
     ((same (Ok same))
      ((conversion $p)
       (if (and (== $t $u) (gslt:alpha-eq $y $b))
           (Ok same)
           (case (modal:claim $moves equation (prove $s $x = $a $p) $profile)
             (((Ok (prove $t $lhs = $rhs $w))
               (if (and (gslt:alpha-eq $lhs $y) (gslt:alpha-eq $rhs $b))
                   (Ok (conversion $w)) (TransportPending literal-image (point $t $y))))
              ($bad $bad)))))
      ($negative (Ok (if (== $t $u) separated different-sort))))))

(= (modal:branch $act $p $q $claim $proof)
   (case (modal:step $act $claim)
     (((Ok $edge)
       (case (modal:image $act (modal:after $claim) (modal:after $edge) $p $q $proof)
         (((Ok $image) (Ok $edge $image)) ($bad $bad))))
      ($bad $bad))))

; Repeated destinations need one row in the receiving frontier.
; Do not identify representatives merely because they are convertible.
(= (modal:rows $act $p $q LNil $keys $done)
   (Ok (coverage (gslt:reverse $done))))
(= (modal:rows $act $p $q (LCons (at-edge $claim $proof) $rest) $keys $done)
   (case (modal:branch $act $p $q $claim $proof)
     (((Ok $edge $child)
       (let $key (gslt:alpha-canon LNil (modal:after $edge))
         (if (gslt:member $key $keys)
             (modal:rows $act $p $q $rest $keys $done)
             (modal:rows $act $p $q $rest (LCons $key $keys) (LCons (at-edge $edge $child) $done)))))
      ($bad $bad))))

; Keep the actual logical choice. No proof search takes place here.
(= (modal:image $act $x $y $old $new $proof)
   (case (Pair $old $new)
     (((Pair (MIs $a) (MIs $b)) (modal:literal-image $act $x $y $a $b $proof))
      ((Pair (MNeg $p) (MNeg $q))
       (let (negated $sub) $proof
         (modal:unary negated (modal:image $act $x $y $p $q $sub))))
      ((Pair (MBinary $_ $a $b) (MBinary $_ $c $d))
       (case $proof
         (((from-left $left) (modal:unary from-left (modal:image $act $x $y $a $c $left)))
          ((from-right $right) (modal:unary from-right (modal:image $act $x $y $b $d $right)))
          ((from-both $left $right)
           (case (modal:image $act $x $y $a $c $left)
             (((Ok $l)
               (case (modal:image $act $x $y $b $d $right)
                 (((Ok $r) (Ok (from-both $l $r))) ($bad $bad))))
              ($bad $bad)))))))
      ((Pair ($op $p) ($op $q))
       (case $proof
         (((coverage $rows) (modal:rows $act $p $q $rows LNil LNil))
          (($tag $claim $sub)
           (case (modal:branch $act $p $q $claim $sub)
             (((Ok $edge $child) (Ok ($tag $edge $child))) ($bad $bad)))))))
      ($constant (Ok $proof)))))

(= (modal:deliver (StageProgram $tip $_ $program) $moves $frames $sign $point $code $p $profile $reading)
   (case (modal:point $moves $point $profile)
     (((Ok (point $s $x))
       (case (modal:code $moves $code $profile)
         (((Ok $q)
           (case (modal:image (Across $frames $moves $profile) $point (point $s $x) $code $q $p)
             (((Ok $evidence)
               (case (modal:verify (Access $frames $program $profile) (point $s $x) $q $sign $evidence)
                 (((Ok) (modal $sign (question $frames (at $tip $s $x) $reading $q) $evidence))
                  ((gslt:refused $_ $_) (TransportPending modal-image (at $tip $s $x)))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (modal:send $path (CheckedModal $stage $sign (question $frames (at $_ $s $x) $reading $code) $proof)
               $library $work)
   (let* (((Ok $n $_) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $n $reading)))
     (case (modal:route $stage $path $library (gslt:route-profile $profile))
       (((Ok $tip $moves)
         (modal:deliver $tip $moves $frames $sign (point $s $x) $code $proof $profile $reading))
        ($bad $bad)))))

(: gslt:transport-transform-modal (-> %Undefined% %Undefined% %Undefined% Atom Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-transform-modal $route $frames $endpoint $formula $receipt $library $work)
   (if (is-ground (quote $route))
       (case (ind:fields via $route)
         (((Ok $path)
           (case (modal:start $frames $endpoint $formula $library $work (replay $receipt))
             (((CheckedModal $stage $sign $question $proof)
               (modal:result (modal:send $path (CheckedModal $stage $sign $question $proof) $library $work)))
              ($bad (modal:result $bad)))))
          ($bad $bad)))
       (gslt:refused "expected a ground route for a modal answer" $route)))
