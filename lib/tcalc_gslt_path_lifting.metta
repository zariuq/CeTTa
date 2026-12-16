; A declaration x ~> y |- C[x] ~> C[y] acts on a path by applying
; the same declaration to each proper step. This needs both the
; actual single-step rule and a context independent of the endpoints.
; Fixed endpoints and additional tests cannot justify this induction.

(= (lift:replace $old $new (token $t))
   (token (if (== $old $t) $new $t)))
(= (lift:replace $old $new (form $children))
   (form (lift:fields $old $new $children)))
(= (lift:fields $old $new LNil) LNil)
(= (lift:fields $old $new (LCons $head $tail))
   (LCons (lift:replace $old $new $head) (lift:fields $old $new $tail)))

; A path can cross sorts. Do not infer the existence of the intervening
; contexts from its two endpoint sorts alone.
(= (lift:fixed LNil) True)
(= (lift:fixed (LCons $instance $rest))
   (case $instance
     (((Instance $sort $_ $_ $_ $_)
       (if (str:starts-with $sort "(sorts ") False (lift:fixed $rest)))
      ($_ False))))
(= (lift:homogeneous $target LNil) True)
(= (lift:homogeneous $target (LCons $rule $rest))
   (let (Readings $_ $cases) (gslt:rewrite-readings $target $rule)
     (and (lift:fixed $cases) (lift:homogeneous $target $rest))))

; Use the receiving signature and the native matcher to abstract the
; selected occurrence. In a bag the remainder is still a bag. Repeated
; occurrences of the same parameter become uses of a single binder.
(= (lift:raise $n $shift (token $text))
   (if (or (== $n 0) (not (str:starts-with $text "$"))) (token $text)
       (form (LCons (token "@apply") (LCons (token $text)
         (gslt:equation-index-tokens (gslt:equation-indices $n $shift)))))))
(= (lift:raise $n $shift (form $children))
   (let $depth (case $children
                 (((LCons (token $head) (LCons $_ LNil))
                   (if (or (== $head "lam") (str:ends-with $head ".")) (+ 1 $shift) $shift))
                  ($_ $shift)))
     (form (lift:raise-list $n $depth $children))))
(= (lift:raise-list $n $shift LNil) LNil)
(= (lift:raise-list $n $shift (LCons $v $rest))
   (LCons (lift:raise $n $shift $v) (lift:raise-list $n $shift $rest)))

(= (lift:arrow LNil $result) (repr $result))
(= (lift:arrow (LCons $arg $rest) $result)
   (format-args "(Arrow {} {})" ((repr $arg) (lift:arrow $rest $result))))
(= (lift:field $types $result)
   (case $types
     ((LNil (repr $result))
      ((LCons $first $_) (format-args "{} (body {})" ((lift:arrow $types $result) (repr $first)))))))

(= (lift:close $n $p $shift)
   (gslt:transform-text (gslt:equation-pattern-lambdas (lift:raise $n $shift $p) (+ $n $shift))))

; Both endpoints constrain the same remainder. In particular removing a
; chosen element from a set may leave a copy in the remainder.
(= (lift:matcher (Filler $signature $x $y $lhs $rhs) $outer $inner $sorts $n)
   (let $body (lift:replace $x "^0" $lhs)
     (format-args "{}(result-sort lift Plug)\n(congruence lift 0 {})\n(congruence lift 1 {})\n(congruence lift 2 {})\n(congruence lift 3 {})\n(result-sort plugged Plug)\n(congruence plugged 0 {})\n(rewrite Plug (at Plug (lift {} {} {} {}) ~> (plugged {})))\n"
        ($signature (lift:field $sorts $inner) (lift:field $sorts $inner)
         (lift:field $sorts $outer) (lift:field $sorts $outer)
         (lift:field (gslt:append $sorts (LCons $inner LNil)) $outer)
         (lift:close $n (token $x) 0) (lift:close $n (token $y) 0)
         (lift:close $n $lhs 0) (lift:close $n $rhs 0) (lift:close $n $body 1)))))

(= (lift:instance (language $n $types $terms $eqs $rules) $label $chosen $cases $miss)
   (case $cases
     (((LCons (Instance $outer $lhs $rhs (LCons (form (LCons (token "step") (LCons (token $inner)
                 (LCons (token $x) (LCons (token $y) LNil))))) LNil) $_) LNil)
       (if (and (and (str:starts-with $x "$") (str:starts-with $y "$"))
                  (and (and (str:starts-with $outer "\"") (str:starts-with $inner "\""))
                    (and (not (== $lhs $rhs)) (and (== (lift:replace $x $y $lhs) $rhs)
                      (== (lift:replace $y $x $rhs) $lhs)))))
             (if (lift:homogeneous (language $n $types $terms $eqs $rules) $rules)
                 (case (gslt:transform-language (language $n $types $terms LNil LNil))
                   (((Compiled 0 0 $signature)
                     (let $matcher (Filler (str:join " " (str:split "\n" $signature)) $x $y $lhs $rhs)
                       (Ok (LCons (LiftImage $label $chosen (parse $outer) (parse $inner) $matcher) LNil))))
                    ($_ $miss)))
                 $miss)
             $miss))
      ($_ $miss))))

(= (lift:consider $map $source $target $program $comparison $rule $miss)
   (case (gslt:edit-declaration $map (drewrite $rule))
     (((drewrite (rewrite $label $ctx (LCons (step (fvar $x) (fvar $y)) LNil) $lhs $rhs $binding))
       (let $mapped (rewrite $label $ctx (LCons (step (fvar $x) (fvar $y)) LNil) $lhs $rhs $binding)
         (case (classes:find $comparison steps $map (SourceReading $source LNil) $program (drewrite $rule))
           (((some (GuardedImage $label $chosen (LCons step LNil) (LCons LNil LNil)))
             (case (gslt:rewrite-readings $target $mapped)
               (((Readings LNil $cases) (lift:instance $target $label $chosen $cases $miss))
                ($_ $miss))))
            ($_ $miss)))))
      ($_ $miss))))

(= (lift:resolve $mode $map $source $target $program $comparison $rule $result)
   (case (Pair $mode $result)
     (((Pair ~>* (TransportPending rewrite-premises $_))
       (lift:consider $map $source $target $program $comparison $rule $result))
      ($_ $result))))

(= (gslt:find-rule-image $name (LCons (LiftImage $label $chosen $outer $inner $matcher) $rest))
   (if (== $name $label) (some (LiftImage $label $chosen $outer $inner $matcher))
       (gslt:find-rule-image $name $rest)))

; A citation may already have a step or path use elsewhere. Here
; induction needs the individual segments of the very same reading.
(= (lift:child $map $laws $rules $proof $profile)
   (case $proof
     (((proof-ref $id)
       (let (RuleImagesWithCitations $_ $table) $rules
         (case (gslt:lookup-type $table $id)
           (((some (ProofUses $_ $_ $image)) (Ok $image))
            (none (gslt:bad "an earlier citation is required" $id))))))
      ($inline (gslt:map-guard-premise $map $laws $rules LNil path $inline $profile)))))

(= (lift:plug $closure $value $profile)
   (gslt:evaluate-proof-application $value $closure (cons-atom $value ()) $profile))

; Equality acts by congruence, once at each occurrence in the body.
(= (lift:conversion $outer $term $proof LNil) (Ok LNil))
(= (lift:conversion $outer $term $proof (LCons $place $rest))
   (case (gslt:equation-place $term $place 0 LNil)
     (((EquationPlace $_ 0 $frames)
       (let* (($part (gslt:lift-path-segment $frames $place $outer $proof))
              ((prove $_ $_ = $next $_) $part))
         (case (lift:conversion $outer $next $proof $rest)
           (((Ok $more) (Ok (LCons $part $more))) ($bad $bad)))))
      ($_ (TransportPending conversion-scope $place)))))

(= (lift:edge (Plug $label $outer $inner $closure $places $scope $profile) $here $x $y $edge)
   (case (lift:plug $closure $y $profile)
     (((Ok $next)
       (case $edge
         (((rewrite $_ $_ $_)
           (lift:proper $label $outer $inner $scope $here $next $x $y $edge))
          ((rewrite $_ $_ $_ $_)
           (lift:proper $label $outer $inner $scope $here $next $x $y $edge))
          ($eq
           (case (lift:conversion $outer $here (prove $inner $x = $y (witness $edge)) $places)
             (((Ok $steps) (Part $next $steps)) ($bad $bad)))))))
      ($bad $bad))))

(= (lift:proper $label $outer $inner $scope $here $next $x $y $edge)
   (let* (($raw (step $inner $x $y (witness $edge)))
          ($premise (case $scope
                     ((LNil $raw)
                      ($sorts (scope (cons-atom sorts (gslt:list-to-tuple $sorts))
                                (gslt:proof-lambdas $raw (gslt:length $sorts))))))))
     (Part $next (LCons (prove $outer $here ~> $next
       (witness (rewrite $label (at) $next (premises $premise)))) LNil))))

(= (lift:edges $plan $here $x LNil) (Part $here LNil))
(= (lift:edges $plan $here $x (LCons $edge $rest))
   (let $y (gslt:equation-edge-end $edge)
     (case (lift:edge $plan $here $x $y $edge)
       (((Part $next $steps)
         (case (lift:edges $plan $next $y $rest)
           (((Part $last $more) (Part $last (gslt:append $steps $more))) ($bad $bad))))
        ($bad $bad)))))

(= (lift:segments $plan $inner $here LNil) (Ok LNil))
(= (lift:segments $plan $inner $here (LCons $piece $rest))
   (case $piece
     (((prove $inner $x $op $y $w)
       (case (lift:edges $plan $here $x (gslt:receipt-fields witness $w))
         (((Part $next $steps)
           (case (lift:segments $plan $inner $next $rest)
             (((Ok $more) (Ok (gslt:append $steps $more))) ($bad $bad))))
          ($bad $bad))))
      ($_ (TransportPending intermediate-sort $piece)))))

(= (lift:open $claim)
   (case $claim
     (((scope $sorts $body)
       (let $fields (gslt:receipt-fields sorts $sorts)
         (case (gslt:strip-equation-lambdas $body (gslt:length $fields))
           (((Ok $path) (Opened $fields $path)) ($bad $bad)))))
      ($plain (Opened LNil $plain)))))

(= (lift:body (LiftImage $name $label $outer $inner $filler) $before $after $path $profile)
   (case (lift:open $path)
     (((Opened $sorts (prove $inner $x ~>* $y $w))
       (let* (($n (gslt:length $sorts))
              ($matcher (lift:matcher $filler $outer $inner $sorts $n))
              ($subject (lift (gslt:proof-lambdas $x $n) (gslt:proof-lambdas $y $n)
                              (gslt:proof-lambdas $before $n) (gslt:proof-lambdas $after $n)))
              ($options (format-args "budget={}" ((gslt:image-rank-limit $profile)))))
         (case (gslt:tuple-list (gslt:run-stage-goal $matcher (derivations Plug $subject) $options))
           (((LCons (edge (prove Plug $_ ~> (plugged $function) $_)) $_)
             (case (gslt:strip-equation-lambdas $function $n)
               (((Ok (lam $body))
                 (let* (($places (gslt:equation-hole-paths $body 0 LNil))
                        ($plan (Plug $label $outer $inner (lam $body) $places $sorts $profile)))
                   (case (lift:plug (lam $body) $x $profile)
                     (((Ok $here) (lift:segments $plan $inner $here (gslt:receipt-fields witness $w)))
                      ($bad $bad)))))
                ($_ (TransportPending context-binder $label)))))
            ($other (TransportPending context-instance $label))))))
      ($other (TransportPending context-premise $name)))))

; Each occurrence of the whole rule in a derived operation receives
; the same path. Preserve the existing outer frames and their addresses.
(= (lift:sites $law $path $sort $ambient $before $after LNil $profile)
   (if (gslt:alpha-eq $before $after) (Ok LNil)
       (TransportPending lift-endpoints ($before $after))))
(= (lift:sites $law $path $sort $ambient $before $after (LCons $place $rest) $profile)
   (case (Pair (gslt:equation-place $before $place $ambient LNil)
               (gslt:equation-place $after $place $ambient LNil))
     (((Pair (EquationPlace $x $depth $frames) (EquationPlace $y $depth $_))
       (case (lift:body $law $x $y $path $profile)
         (((Ok $steps)
           (let $next (gslt:fill-equation-place $frames $y)
             (case (lift:sites $law $path $sort $ambient $next $after $rest $profile)
               (((Ok $later) (Ok (gslt:append (gslt:lift-path-segments $frames $place $sort $steps) $later)))
                ($bad $bad)))))
          ($bad $bad))))
      ($_ (TransportPending lift-position $place)))))

(= (lift:carry $law $map $laws $rules $source $address $before $after $from $to $ambient $premises $profile)
   (case $premises
     (((premises $proof)
       (case (lift:child $map $laws $rules $proof $profile)
         (((Ok $path)
           (case (gslt:image-places $map $source $ambient (gslt:receipt-fields at $address) $profile)
             (((Ok $sites)
               (case (lift:sites $law $path $from $ambient $before $after $sites $profile)
                 (((Ok $segments) (PathPart $to $segments)) ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($_ (TransportPending lift-premises $premises)))))
