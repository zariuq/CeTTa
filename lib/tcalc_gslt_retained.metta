; An unchanged inference is a proof transformer at its receiving
; occurrence. Its premises retain their original order and local scopes.
; Only a different rule body requires a new derivation.

(= (retained:arguments $env $ports $terms)
   (let $args (gslt:parameter-terms $env (gslt:select-ports $ports $terms))
     (if (== $args LNil) arguments
         (parse (gslt:image-call "arguments" $args)))))

(= (retained:call (Ports $language $readings $context $env) (judgment $j $args))
   (let* (((some $ports) (gslt:judgment-ports $j $readings))
          ((some $i) (gslt:index-of $ports $readings 0)))
     (case $ports
       (((JudgmentPorts $j (PortTelescope $names $types) $ins $outs ordinary)
         (let* (($values (gslt:port-patterns (PortTelescope $names $types)
                          (gslt:inference-patterns (gslt:language-terms $language) $context $args)))
                ($fields (gslt:inference-arguments unique $language $context LNil
                            (gslt:port-instance (PortTelescope $names $types) $values) $values)))
           (if (== $names LNil)
               (some ($i (retained:arguments $env $ins $fields) (retained:arguments $env $outs $fields)))
               (some ($i (retained:arguments $env (gslt:append $ins $outs) $fields))))))
        ($computed none)))))

(= (retained:openings LNil) 0)
(= (retained:openings (LCons $p $ps))
   (+ (retained:openings $ps)
      (case $p
        (((opening $_ $_ $body) (+ 1 (retained:openings $body)))
         ((assuming $_ $body) (retained:openings $body))
         ($other 0)))))

; A one-step premise must remain available as one step. A mere path
; interpretation may instead give a derived proof with weaker premises.
(= (retained:needs-step LNil) False)
(= (retained:needs-step (LCons $p $ps))
   (or (case $p
         (((proving "~>" $_ $_ $_ $_) True)
          ((opening $_ $_ $body) (retained:needs-step $body))
          ((assuming $_ $body) (retained:needs-step $body))
          ($other False)))
       (retained:needs-step $ps)))

(= (retained:observes-step LNil) False)
(= (retained:observes-step (LCons (dinference $_ $_ $ps $_) $rest))
   (or (retained:needs-step $ps) (retained:observes-step $rest)))

; Compare the resolved terms with the formal telescope abstracted once,
; including uses in conditions. The positions are local to the rule.
(= (retained:abstract (dinference $site $ctx $ps $goal))
   (let* (($names (gslt:inference-names $ctx))
          ($slots (gslt:scope-name-list 0 (gslt:length $names)))
          ($subst (InstantiateFormals $names (gslt:formal-values $slots))))
     (dinference $site (gslt:scope-values $ctx)
       (gslt:edit-judgment-premises $subst $ps)
       (gslt:edit-judgment-premise $subst $goal))))

(= (retained:find $rule LNil $i) none)
(= (retained:find $rule (LCons $target $rest) $i)
   (let* (((dinference $site $_ $_ $_) $rule)
          ((dinference $label $ctx $_ $_) $target))
     (if (and (== $site $label)
              (or (== $rule $target) (== (retained:abstract $rule) (retained:abstract $target))))
         (some $i (gslt:inference-names $ctx))
         (retained:find $rule $rest (+ $i 1)))))

(= (retained:plan $mode $language $readings $rules (dinference $_ $_ $original $_)
     (dinference $site $context $premises $conclusion) $checks)
   (if (or (and (== $mode paths) (retained:needs-step $premises))
           (not (== (gslt:image-apartness $original) (gslt:image-apartness $premises))))
       none
       (case (retained:find (dinference $site $context $premises $conclusion) $rules 0)
         (((some $i $vars)
           (let* (($env (gslt:parameter-bindings $context 0))
                  ($ports (Ports $language $readings $context $env))
                  ($test (gslt:image-test $context $checks)))
             (case (retained:call $ports $conclusion)
               (((some $fields)
                 (let $body (cons-atom sequent (gslt:list-to-tuple
                                (gslt:append (gslt:tuple-list $fields) (LCons (context) LNil))))
                   (some (DeclaredInference $i $vars
                             (retained:openings $premises) $body $test))))
                (none none)))))
          (none none)))))

; A stand-alone application pins every formal, including parameters
; absent from the conclusion. Native replay checks the supplied parents.
(= (retained:instance $i LNil) $i)
(= (retained:instance $i (LCons $first $rest))
   (cons-atom instance (cons-atom $i (gslt:list-to-tuple (LCons $first $rest)))))

(= (retained:apply (DeclaredInference $i $vars $width $body $_) $args $initial $parents $profile)
   (case (gslt:apply-proof-image $body 0 (gslt:length $vars) $args $profile)
     (((Ok $claim)
       (if (gslt:earlier-citations (gslt:length $initial) $parents)
           (let* (($site (retained:instance $i (gslt:scope-zip $vars (gslt:tuple-list $args))))
                  ($uses (cons-atom parents (gslt:list-to-tuple $parents)))
                  ($node (inference (gslt:proof-without-assumptions $claim) $site
                           (fresh 0 $width) $uses (reads) (members))))
             (ProofAt (gslt:append $initial (LCons $node LNil)) (+ (gslt:length $initial) 1)))
           (gslt:bad "an image premise needs an earlier target proof" $parents)))
      ($bad $bad))))

; Local binders and hypotheses belong only to the cited child. The
; source reader reports the exact changes at each premise occurrence.
(= (retained:additions LNil) (Ok LNil))
(= (retained:additions (LCons $change $rest))
   (case $change
     (((with $fact) (case (retained:additions $rest)
                     (((Ok $xs) (Ok (LCons $fact $xs))) ($bad $bad))))
      ($other (TransportPending premise-context $change)))))

(= (retained:context $mapping $names $ambient $changes $profile)
   (if (== $changes (changes)) (Ok $ambient)
       (retained:context-in $mapping $names $ambient $changes $profile)))
(= (retained:context-in (ProofMap $syntax $_ $_
      (ScopeBoundary $_ $_ (ContextImages $modes $families $_)) $_) $names $ambient $changes $profile)
   (case (retained:additions (gslt:receipt-fields changes $changes))
     (((Ok $extra)
       (let $facts (gslt:stage-hypotheses $syntax $modes $families $extra)
         (case (gslt:instantiate-scope $names $facts $profile)
           (((Ok $local) (Ok (gslt:dedup-append $ambient $local)))
            ($bad $bad)))))
      ($bad $bad))))

(= (retained:children $map $source $parent $port LNil $names $given $ambient $board $profile)
   (Ok $board LNil))
(= (retained:children $map $source $parent $port (LCons $child $rest) $names $given $ambient $board $profile)
   (let (SourceDerivation $_ $_ $edges $_ $_) $source
     (case (gslt:scope-citation $edges $parent $port)
       (((some (PremiseProof $child $_ $changes))
         (case (retained:context $map $names $ambient $changes $profile)
           (((Ok $ctx)
             (case (gslt:compose-proof $map $source (SourceAt $child $names $given) $ctx $board $profile)
               (((Built $next $slot)
                 (case (retained:children $map $source $parent (+ 1 $port) $rest $names $given $ambient $next $profile)
                   (((Ok $after $slots) (Ok $after (LCons $slot $slots))) ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        ($other (TransportPending source-premise ($parent $port)))))))

; A proof can pin just a subset of the formals. Rename the keys by
; declaration position, leaving the terms to the language interpretation.
(= (retained:keys $keys LNil) LNil)
(= (retained:keys $keys (LCons ($name $value) $rest))
   (let (some $key) (gslt:lookup-type $keys $name)
     (LCons ($key $value) (retained:keys $keys $rest))))

(= (retained:compose $map $source $pos $index $from $to $names $given $ambient
     (ProofBoard $before $size $next $cache $bodies) $profile)
   (let* (((ProofMap $syntax $_ $_ $_ $_) $map)
          ((SourceDerivation $nodes $_ $_ $_ $_) $source)
          ((some (inference $claim $site (fresh $old $width) $parents (reads) (members)))
            (gslt:nth $nodes (- $pos 1)))
          ((LCons $_ $args) (gslt:site-arguments $site))
          ($keys (if (== $from $to) $args (retained:keys (gslt:scope-zip $from $to) $args)))
          ($mapped (gslt:stage-assignment $syntax $keys))
          ($local (gslt:scope-zip (gslt:scope-name-list $old $width) (gslt:scope-name-list $next $width)))
          ($board (ProofBoard $before $size (+ $next $width) $cache $bodies)))
     (case (gslt:interpret-proof-sequent $map $claim $names $ambient $profile)
       (((Ok $image)
         (case (if (== $args LNil) (Ok LNil) (gslt:instantiate-scope $names $mapped $profile))
           (((Ok $bindings)
             (case (retained:children $map $source $pos 1 (gslt:receipt-fields parents $parents)
                       (gslt:append $local $names) $given $ambient $board $profile)
               (((Ok $after $slots)
                 (let $uses (cons-atom parents (gslt:list-to-tuple $slots))
                   (gslt:append-proof-node $after (inference $image (retained:instance $index $bindings)
                     (fresh $next $width) $uses (reads) (members)))))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))
