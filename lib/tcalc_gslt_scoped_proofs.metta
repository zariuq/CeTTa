; Application of a schematic proof to source premises. A proof argument is
; a closure over its names and proofs of its hypotheses. Forcing it in a
; receiving context weakens its ordinary steps and reopens its own binders.

(= (gslt:proof-with-context (sequent $mode $input $output $old) $context)
   (sequent $mode $input $output $context))
(= (gslt:proof-with-context (sequent $mode $arguments $old) $context)
   (sequent $mode $arguments $context))

(= (gslt:scope-name-atom $index) (parse (format-args "@{}" ($index))))
(= (gslt:scope-name-list $first $count)
   (if (== $count 0) LNil (LCons (gslt:scope-name-atom $first) (gslt:scope-name-list (+ $first 1) (- $count 1)))))

(= (gslt:scope-zip LNil LNil) LNil)
(= (gslt:scope-zip (LCons $key $keys) (LCons $value $values))
   (LCons ($key $value) (gslt:scope-zip $keys $values)))

(= (gslt:scope-keys LNil) LNil)
(= (gslt:scope-keys (LCons ($key $value) $rest)) (LCons $key (gslt:scope-keys $rest)))
(= (gslt:scope-values LNil) LNil)
(= (gslt:scope-values (LCons ($key $value) $rest)) (LCons $value (gslt:scope-values $rest)))

; Abstract scope names while shifting any free bound indices (i >= depth)
; above the newly introduced lambdas, and respecting local binder labels.
(= (gslt:abstract-scope-in $names $count $shadowed $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $label $body))
       (let $next (case $label (((some $lbl) (LCons $lbl $shadowed)) (none $shadowed)))
         (cons-atom $head (cons-atom (gslt:abstract-scope-in $names $count $next (+ $depth 1) $body) ()))))
      (none
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (map-atom $term $part (gslt:abstract-scope-in $names $count $shadowed $depth $part))
           (case (gslt:evidence-index $term)
             (((some $idx)
               (if (< $idx $depth) $term (gslt:bound-index-atom (+ $idx $count))))
              (none
               (if (and (== (get-metatype $term) Symbol) (gslt:member (repr $term) $shadowed))
                   $term
                   (case (gslt:index-of $term $names 0)
                     (((some $i) (gslt:bound-index-atom (+ $depth (- $count (+ $i 1)))))
                      (none $term))))))))))))

(= (gslt:abstract-scope $names $depth $term)
   (gslt:abstract-scope-in $names (gslt:length $names) LNil $depth $term))

; A derived operator may have introduced a beta redex even with
; no local names to replace. Instantiate it in the same binder engine.
(= (gslt:instantiate-scope $bindings $term $profile)
   (if (== $bindings LNil) (gslt:normalize-equation-term $term 0 $profile)
       (let* (($names (gslt:scope-keys $bindings))
              ($body (gslt:abstract-scope $names 0 $term))
              ($function (gslt:proof-lambdas $body (gslt:length $names))))
         (gslt:evaluate-proof-application $term $function (gslt:list-to-tuple (gslt:scope-values $bindings)) $profile))))

(= (gslt:scope-citation LNil $node $port) none)
(= (gslt:scope-citation (LCons (premise $source $i $child $names $changes) $rest) $node $port)
   (if (and (== $source $node) (== $i $port)) (some (PremiseProof $child $names $changes))
       (gslt:scope-citation $rest $node $port)))

(= (gslt:scope-instance LNil $node) none)
(= (gslt:scope-instance (LCons (instance $pos $site $bindings) $rest) $node)
   (if (== $pos $node) (some ($site $bindings)) (gslt:scope-instance $rest $node)))

(= (gslt:scope-hypotheses LNil) (Ok LNil))
(= (gslt:scope-hypotheses (LCons $change $rest))
   (case $change
     (((with (binding $name $sort)) (gslt:scope-hypotheses $rest))
      ((with $fact)
       (case (gslt:scope-hypotheses $rest)
         (((Ok $facts) (Ok (LCons $fact $facts))) ($other $other))))
      ($other (TransportPending premise-context $change)))))

(= (gslt:permanent-hypotheses $limit LNil) LNil)
(= (gslt:permanent-hypotheses $limit (LCons $fact $rest))
   (let $tail (gslt:permanent-hypotheses $limit $rest)
     (case $fact
       (((binding $name $sort) (LCons $fact $tail))
        ($other (if (< (gslt:hypothesis-family $fact) $limit) (LCons $fact $tail) $tail))))))

(= (gslt:remaining-bindings $formals LNil) LNil)
(= (gslt:remaining-bindings $formals (LCons $entry $rest))
   (let $tail (gslt:remaining-bindings $formals $rest)
     (case $entry
       (((binding $name $sort) (if (gslt:member $name $formals) $tail (LCons $entry $tail)))
        ($other (LCons $entry $tail))))))

(= (gslt:receiving-sequent $limit $ambient $raw $names $formals $profile)
   (let* (($raw-context (gslt:receipt-fields context (gslt:proof-context $raw)))
          ($remaining (gslt:remaining-bindings $formals $raw-context))
          ($sequent (gslt:proof-with-context $raw (cons-atom context (gslt:list-to-tuple $remaining)))))
     (case (gslt:instantiate-scope $names $sequent $profile)
       (((Ok $claim)
         (let* (($facts (gslt:permanent-hypotheses $limit (gslt:receipt-fields context (gslt:proof-context $claim))))
                ($context (gslt:dedup-append $ambient $facts)))
           (Ok (gslt:proof-with-context $claim (cons-atom context (gslt:list-to-tuple $context))) $context)))
        ($other $other)))))

(= (gslt:sequent-hypothesis $sequent $slot)
   (gslt:nth (gslt:receipt-fields context (gslt:proof-context $sequent)) (- $slot 1)))

(= (gslt:append-proof-node (ProofBoard $reverse $count $next $cache $bodies) $node)
   (let $index (+ $count 1) (Built (ProofBoard (LCons $node $reverse) $index $next $cache $bodies) $index)))

(= (gslt:proof-at (ProofBoard $nodes $count $next $cache $bodies) $index)
   (gslt:nth $nodes (- $count $index)))

(= (gslt:alpha-member $item LNil) False)
(= (gslt:alpha-member $item (LCons $head $rest))
   (if (gslt:alpha-eq $item $head) True (gslt:alpha-member $item $rest)))

(= (gslt:all-alpha-member LNil $right) True)
(= (gslt:all-alpha-member (LCons $item $rest) $right)
   (if (gslt:alpha-member $item $right) (gslt:all-alpha-member $rest $right) False))

(= (gslt:same-proof-sequent $a $b)
   (let* (($left (gslt:receipt-fields context (gslt:proof-context $a)))
          ($right (gslt:receipt-fields context (gslt:proof-context $b))))
     (and (gslt:alpha-eq (gslt:proof-without-assumptions $a) (gslt:proof-without-assumptions $b))
          (and (gslt:all-alpha-member $left $right) (gslt:all-alpha-member $right $left)))))

(= (gslt:check-graft $claim $result)
   (case $result
     (((Built $board $root)
       (let (some $node) (gslt:proof-at $board $root)
         (if (gslt:same-proof-sequent (gslt:proof-sequent $node) $claim) $result
             (gslt:bad "the supplied proof has a different sequent at the premise use" ($claim (gslt:proof-sequent $node))))))
      ($other $other))))

(= (gslt:compose-proof $mapping $source $job $ambient (ProofBoard $nodes $count $next $cache $bodies) $profile)
   (let $key ($job $ambient)
     (case (gslt:lookup-type $cache $key)
       (((some $root) (Built (ProofBoard $nodes $count $next $cache $bodies) $root))
        (none
         (case (gslt:compose-step $mapping $source $job $ambient (ProofBoard $nodes $count $next $cache $bodies) $profile)
           (((Built (ProofBoard $new $size $fresh $used $definitions) $at)
             (Built (ProofBoard $new $size $fresh (LCons ($key $at) $used) $definitions) $at))
            ($other $other))))))))

(= (gslt:compose-children $mapping $source LNil $ambient $board $profile) (Ok $board LNil))
(= (gslt:compose-children $mapping $source (LCons $job $rest) $ambient $board $profile)
   (case (gslt:compose-proof $mapping $source $job $ambient $board $profile)
     (((Built $next $root)
       (case (gslt:compose-children $mapping $source $rest $ambient $next $profile)
         (((Ok $after $children) (Ok $after (LCons $root $children))) ($other $other))))
      ($other $other))))

(= (gslt:image-jobs $image LNil) LNil)
(= (gslt:image-jobs $image (LCons $pos $rest))
   (LCons (ImageAt $image $pos) (gslt:image-jobs $image $rest)))

; A computed step can cite a judgment below a binder. Its checked
; child extends the caller by one contiguous block of local names.
; Recover the block in declaration order, even when the context was
; written in a different order. Sibling calls reopen their own scopes.
(= (gslt:computation-scope (ProofMap $syntax $_ $_ $_ $_) $caller $child $names $ambient
     (ProofBoard $nodes $size $next $cache $bodies) $profile)
   (let* (($fields (gslt:receipt-fields context (gslt:proof-context (gslt:proof-sequent $child))))
          ($local (gslt:filter-out (gslt:proof-bound-names $fields) $caller))
          ($width (gslt:length $local))
          ($board (ProofBoard $nodes $size $next $cache $bodies)))
     (if (== $width 0) (Ok $names $ambient $board)
         (let* (($top (gslt:fresh-above $local 0))
                ($old (gslt:scope-name-list (- $top $width) $width))
                ($first (gslt:fresh-above (gslt:proof-bound-names $ambient) 0))
                ($new (gslt:scope-name-list $first $width))
                ($env (gslt:append (gslt:scope-zip $old $new) $names))
                ($bindings (gslt:ordered-proof-bindings $fields $old))
                ($mapped (gslt:stage-hypotheses $syntax LNil LNil $bindings))
                ($limit (gslt:fresh-above $new $next)))
           (case (gslt:instantiate-scope $env $mapped $profile)
             (((Ok $more) (Ok $env (gslt:append $ambient $more)
                            (ProofBoard $nodes $size $limit $cache $bodies)))
              ($bad $bad)))))))

(= (gslt:computation-children $map $source $caller LNil $names $given $ambient $board $profile)
   (Ok $board LNil))
(= (gslt:computation-children $map $source $caller (LCons $pos $rest) $names $given $ambient $board $profile)
   (let* (((SourceDerivation $nodes $_ $_ $_ $_) $source)
          ((some $child) (gslt:nth $nodes (- $pos 1))))
     (case (gslt:computation-scope $map $caller $child $names $ambient $board $profile)
       (((Ok $env $context $ready)
         (case (gslt:compose-proof $map $source (SourceAt $pos $env $given) $context $ready $profile)
           (((Built $next $root)
             (case (gslt:computation-children $map $source $caller $rest $names $given $ambient $next $profile)
               (((Ok $after $children) (Ok $after (LCons $root $children)))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:compose-step $mapping (SourceDerivation $nodes $instances $edges $computations $definitions) (SourceAt $pos $names $given)
                      $ambient $board $profile)
   (let $source (SourceDerivation $nodes $instances $edges $computations $definitions)
    (case (gslt:nth $nodes (- $pos 1))
     (((some (inference $claim $applied $fresh $parents (reads) (members)))
       (let $site (gslt:site-index $applied)
         (case (gslt:scope-instance $instances $pos)
           (((some ($site $bindings))
             (gslt:compose-source-rule $mapping $source $pos $site $bindings $names $given $ambient $board $profile))
            (none (gslt:compose-source-application $mapping $source $pos $claim $site $parents
                    $names $given $ambient $board $profile))))))
      ((some (assumption $claim $slot))
       (let (some $fact) (gslt:sequent-hypothesis $claim $slot)
         (case (gslt:lookup-type $given $fact)
           (((some $job) (gslt:compose-proof $mapping $source $job $ambient $board $profile))
            (none (gslt:compose-source-assumption $mapping $claim $fact $names $ambient $board $profile))))))
      ((some (computed (sequent $mode $in $out $context) $site $claim))
       (gslt:compose-source-computation $mapping $mode (gslt:checked-computation $computations $pos)
         $names $ambient LNil $board $profile))
      ((some (computed (sequent $mode $in $out $context) $site $claim $parents))
       (let $caller (gslt:proof-bound-names (gslt:receipt-fields context $context))
         (case (gslt:computation-children $mapping $source $caller (gslt:receipt-fields parents $parents)
                 $names $given $ambient $board $profile)
           (((Ok $ready $positions)
             (gslt:compose-source-computation $mapping $mode (gslt:checked-computation $computations $pos)
               $names $ambient $positions $ready $profile))
            ($bad $bad)))))
      ($other (TransportPending source-evidence $pos))))))

(= (gslt:interpret-proof-sequent (ProofMap $syntax $rules $proofs
        (ScopeBoundary $family-limit $rule-limit (ContextImages $modes $families $prefix)) $calculus)
     $sequent $names $ambient $profile)
   (let $image (gslt:stage-sequent
                 (gslt:interp-with-judgments $syntax (Indexed $modes $families (Positions LNil LNil)))
                 (gslt:proof-without-assumptions $sequent))
     (case (gslt:instantiate-scope $names $image $profile)
       (((Ok $claim) (Ok (gslt:proof-with-context $claim (cons-atom context (gslt:list-to-tuple $ambient)))))
        ($bad $bad)))))

(= (gslt:compose-source-assumption (ProofMap $syntax $rules $proofs
        (ScopeBoundary $families-count $rules-count (ContextImages $modes $families $prefix)) $calculus)
     $claim $fact $names $ambient $board $profile)
   (let* (($mapping (ProofMap $syntax $rules $proofs
                       (ScopeBoundary $families-count $rules-count (ContextImages $modes $families $prefix)) $calculus))
          ((LCons $mapped LNil) (gslt:stage-hypotheses $syntax $modes $families (LCons $fact LNil))))
     (case (gslt:instantiate-scope $names $mapped $profile)
       (((Ok $required)
         (case (gslt:index-of $required $ambient 1)
           (((some $slot)
             (case (gslt:interpret-proof-sequent $mapping $claim $names $ambient $profile)
               (((Ok $image) (gslt:append-proof-node $board (assumption $image $slot))) ($bad $bad))))
            (none (gslt:bad "the source hypothesis lacks a proof argument" $required)))))
        ($bad $bad)))))

; A receiving rule may derive additional judgment premises. Insert each
; derivation once at its use. A judgment number in a computation names
; a local port, while a parent number addresses the whole proof.
(= (gslt:rule-bindings LNil $start $rev) (gslt:reverse $rev))
(= (gslt:rule-bindings (LCons $sort $more) $start $rev)
   (gslt:rule-bindings $more (+ $start 1) (LCons (binding (gslt:scope-name-atom $start) $sort) $rev)))

(= (gslt:weaken-rule-node $context $width $base $node)
   (let* (($raw (gslt:proof-sequent $node))
          ($facts (gslt:receipt-fields context (gslt:proof-context $raw)))
          ($seq (gslt:proof-with-context $raw (cons-atom context (gslt:list-to-tuple (gslt:append $context $facts))))))
     (case $node
       (((inference $_ $site (fresh $first $n) $parents $reads $members)
         (inference $seq $site (fresh (+ $first $width) $n)
                    (gslt:rule-parents $base $parents) $reads $members))
        ((computed $_ $site $proof $parents) (computed $seq $site $proof (gslt:rule-parents $base $parents)))
        ((computed $_ $site $proof) (computed $seq $site $proof))
        ((assumption $_ $slot) (assumption $seq (+ $slot (gslt:length $context))))))))

(= (gslt:rule-parents $base $parents)
   (cons-atom parents (map-atom (cdr-atom $parents) $id (+ $id $base))))

(= (gslt:insert-rule-nodes LNil $context $width $base $rev $n) (Inserted $rev $n))
(= (gslt:insert-rule-nodes (LCons $row $rest) $context $width $base $rev $n)
   (gslt:insert-rule-nodes $rest $context $width $base
     (LCons (gslt:weaken-rule-node $context $width $base $row) $rev) (+ $n 1)))

; Each premise opens the surrounding telescope from the same
; context. Siblings share the binder numbers, even when their proof
; nodes occupy disjoint intervals on the board.
(= (gslt:insert-rule-graph (ProofBoard $rev $base $start $cache $bodies)
     (RuleGraph $mode $site $sorts $previous $uses))
   (let* (($width (gslt:length $sorts))
          ($names (gslt:reverse (gslt:scope-name-list $start $width)))
          ($context (gslt:rule-bindings $sorts $start LNil))
          ($nodes (if (== $width 0) $previous (classes:reopen $names 0 $previous)))
          ((Inserted $rows $size) (gslt:insert-rule-nodes (gslt:reverse $nodes) $context (+ $start $width) $base $rev $base)))
     (InsertedGraph (ProofBoard $rows $size $start $cache $bodies) $base)))

(= (gslt:insert-parents LNil $board $seen $rev) (InsertedParents $board (gslt:reverse $rev)))
(= (gslt:insert-parents (LCons $use $rest) $board $seen $rev)
   (case $use
     (((RuleParent (RuleGraph $mode $site $sorts $previous $uses) $slot)
       (let* (($graph (RuleGraph $mode $site $sorts $previous $uses))
              ($existing (if (== $slot 1) none (gslt:lookup-type $seen $graph)))
              ((InsertedGraph $after $base)
               (case $existing (((some $start) (InsertedGraph $board $start))
                                (none (gslt:insert-rule-graph $board $graph)))))
              ((some $id) (gslt:nth $uses (- $slot 1))))
         (gslt:insert-parents $rest $after (LCons ($graph $base) $seen) (LCons (+ $base $id) $rev))))
      ($id (gslt:insert-parents $rest $board $seen (LCons $id $rev))))))

(= (gslt:emit-computation $frames $mode $openings $bindings $reading $context $expected $children $board $profile)
   (let* (((Pair $image $uses) (gslt:link-arguments $reading $children))
          ((InsertedParents $after $parents) (gslt:insert-parents $uses $board LNil LNil)))
     (case (gslt:apply-computation $openings $bindings $image $profile)
       (((Ok $instance)
         (let $node (gslt:connect-computation (gslt:computed-instance $frames $mode $instance $context) $parents)
           (if (if (== $expected none) True (gslt:same-proof-sequent (gslt:proof-sequent $node) $expected))
               (gslt:append-proof-node $after $node)
               (gslt:bad "the computation has a different receiving sequent" $expected))))
        ($bad $bad)))))

; When the source was a bare proof, the first added premise supplies
; the receiving computation's mode and site. Native replay checks every
; reconstructed row, the order of the links and the external boundary.
(= (gslt:close-rule-reading $reading)
   (let (Pair $image $uses) (gslt:link-arguments $reading LNil)
     (case $uses
       ((LNil $reading)
        ((LCons (RuleParent (RuleGraph $mode $site $_ $_ $_) $_) $_)
         (let* (((InsertedParents (ProofBoard $rev $_ $_ $_ $_) $parents)
                 (gslt:insert-parents $uses (ProofBoard LNil 0 0 LNil LNil) LNil LNil))
                ($fields (cons-atom parents (gslt:list-to-tuple $parents)))
                ($context (Enclosing LNil $rev $mode $site (LCons $fields LNil)))
                ($claim (gslt:reading-claim $image))
                ((prove $s $x $op $y $_) $claim))
           (ComputationReading LNil (prove $s $x $op $y (gslt:replace-root declared $context $claim)))))))))

(= (gslt:compose-source-computation (ProofMap $syntax $rules $proofs $boundary
                                     (ComputationImages $laws $renames $source $target $rewrites))
     $mode (some ($openings $claim)) $names $ambient $children $board $profile)
   (case (gslt:computation-mode $source $mode)
     (((some (ComputationMode $name $mode $site $kind))
       (let $label (gslt:get-or (gslt:lookup-type $renames $name) $name)
         (case (gslt:computation-named $target $label)
           (((some (ComputationMode $label $to $producer $kind))
             (let (Pair $frames $body) (view:graph $claim)
               (case (gslt:map-computation-claim $syntax $laws $rewrites $body $profile)
                 (((Ok $image)
                   (gslt:emit-computation $frames (ComputationMode $label $to $producer $kind) $openings $names $image
                     (cons-atom context (gslt:list-to-tuple $ambient)) none $children $board $profile))
                  ($bad $bad)))))
            ($other (TransportPending computation-declaration $label))))))
      ($other (TransportPending computation-declaration $mode)))))
(= (gslt:compose-source-computation $mapping $mode none $names $ambient $children $board $profile)
   (TransportPending computation-reading $mode))

(= (gslt:proof-relation $claim)
   (case $claim
     (((scope $sorts $body) (gslt:proof-relation $body))
      ((prove $sort $a $op $b $witness) $op)
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body)) (gslt:proof-relation $body))
          (none $claim)))))))

(= (gslt:map-computation-claim $syntax $laws (RewriteImages $mode $rewrites) (proof-graph $citations $root) $profile)
   (let* (($relation (gslt:proof-relation $root))
          ($kind (if (== $relation =) equation path)))
     (case (gslt:map-computation-graph $kind $syntax $laws $rewrites (proof-graph $citations $root) $profile)
       (((Ok (ComputationReading $definitions $image))
         (if (and (== $mode steps) (== $relation ~>))
             (case (gslt:one-step-image $image)
               (((Ok $step) (Ok (ComputationReading $definitions $step))) ($bad $bad)))
             (Ok (ComputationReading $definitions $image))))
        ($other $other)))))

(= (gslt:compose-source-rule (ProofMap $syntax $rules $proofs $boundary $calculus) $source
                             $pos $site $bindings $names $given $ambient $board $profile)
   (let* (((some (dinference $name $context $premises $conclusion)) (gslt:nth $rules $site))
          ($arguments (gslt:map-instance-arguments $syntax (gslt:tuple-list $bindings) (gslt:inference-names $context)))
          ($instance (case $arguments
                       (((Ok $operands) (gslt:instantiate-scope $names $operands $profile))
                        ($bad $bad)))))
     (case $instance
       (((Ok $actual)
         (case (gslt:checked-image $proofs (occurrence $site $name) (gslt:list-to-tuple $actual) $profile)
           (((some (DeclaredInference $index $vars $_ $_ none))
             (retained:compose (ProofMap $syntax $rules $proofs $boundary $calculus)
               $source $pos $index (gslt:inference-names $context) $vars $names $given $ambient $board $profile))
            ((some (ImageWitness $family $count $proof $observed))
             (let* (($reverse (gslt:reverse (gslt:receipt-fields derivation $proof)))
                    ((LCons (inference $probe $rule (fresh $first $width) (parents $root) (reads) (members)) $rest) $reverse)
                    ($formals (gslt:scope-name-list $first $width))
                    ($images (gslt:scope-zip $formals $actual))
                    ($env (ImageContext (gslt:reverse $rest) $family $count $pos $names $given $images $formals $observed)))
               (case (gslt:bad-in $actual)
                 ((none (gslt:compose-proof (ProofMap $syntax $rules $proofs $boundary $calculus)
                          $source (ImageAt $env $root) $ambient $board $profile))
                  ((some $bad) $bad)))))
            (none (gslt:bad "the source rule has no schematic image" $name))
            ($other $other))))
        ($other $other)))))

(= (gslt:compose-step (ProofMap $syntax $rules $proofs (ScopeBoundary $family-limit $rule-limit $contexts) $calculus)
     $source (ImageAt (ImageContext $nodes $first $count $parent $names $given $images $formals $observed) $pos) $ambient $board $profile)
   (let (some $node) (gslt:nth $nodes (- $pos 1))
     (let* (($mapping (ProofMap $syntax $rules $proofs (ScopeBoundary $family-limit $rule-limit $contexts) $calculus))
            ($image (ImageContext $nodes $first $count $parent $names $given $images $formals $observed))
            ((ImageEvidence $computations $proof-families) $observed)
            ($claim (gslt:receiving-sequent $family-limit $ambient (gslt:proof-sequent $node) $images $formals $profile)))
       (case $claim
         (((Ok $sequent $context)
           (case $node
             (((assumption (sequent $mode (proof-binding $captures) $out $old) $slot)
               (TransportPending scoped-proof-argument $pos))
              ((computed (sequent $mode proof-arguments $out $old) $site $binding)
               (TransportPending scoped-proof-argument $pos))
              ((assumption $raw $slot)
               (let* (((some $fact) (gslt:sequent-hypothesis $raw $slot))
                      ($family (gslt:hypothesis-family $fact))
                      ($wanted (gslt:proof-family-sequent $calculus $proof-families $family $sequent)))
                 (if (< $family $family-limit)
                     (gslt:compose-hypothesis $sequent $context $fact $images $board $profile)
                     (if (and (>= $family $first) (< $family (+ $first $count)))
                         (gslt:check-graft $wanted (gslt:compose-premise $mapping $source $image
                           (+ (- $family $first) 1) LNil LNil $context $board $profile))
                         (gslt:bad "the image cites a private hypothesis outside its premise ports" $fact)))))
              ((inference $raw $site $fresh $parents (reads) (members))
               (let $citations (gslt:receipt-fields parents $parents)
                 (if (< (gslt:site-index $site) $rule-limit)
                     (gslt:compose-target-rule $mapping $source $image $sequent $site $fresh $citations $ambient $board $profile)
                     (gslt:compose-image-application $mapping $source $image $sequent $citations $context $board $profile))))
              ((computed (sequent $mode $in $out $old) $site $proof)
               (gslt:compose-target-computation $calculus (gslt:checked-computation $computations $pos)
                 $images $sequent LNil $board $profile))
              ((computed $raw $site $proof $parents)
               (let $children (gslt:image-jobs $image (gslt:receipt-fields parents $parents))
                 (case (gslt:compose-children $mapping $source $children $ambient $board $profile)
                   (((Ok $ready $positions)
                     (gslt:compose-target-computation $calculus (gslt:checked-computation $computations $pos)
                       $images $sequent $positions $ready $profile))
                    ($bad $bad)))))
              ($other (TransportPending target-evidence $pos)))))
          ($other $other))))))

(= (gslt:receiving-proof-sequent (ComputationImages $laws $renames $source $target $rewrites)
     (sequent $mode $in $out $context))
   (let (some (ComputationMode BuiltinProof $observed $producer exact))
        (gslt:computation-named $target BuiltinProof)
     (sequent $observed $in $out $context)))

(= (gslt:proof-family-sequent $calculus $families $family $sequent)
   (if (gslt:member $family $families)
       (gslt:receiving-proof-sequent $calculus $sequent)
       $sequent))

(= (gslt:observer-computation $target $mode $input)
   (case $input
     (((arguments $sort $left $op $right) (gslt:computation-named $target BuiltinProof))
      ($other (gslt:computation-mode $target $mode)))))

(= (gslt:compose-target-computation (ComputationImages $laws $renames $source $target $rewrites)
     (some ($openings $claim)) $bindings (sequent $mode $in $out $context) $children $board $profile)
   (case (gslt:observer-computation $target $mode $in)
     (((some (ComputationMode $name $receiving $site $kind))
       (let (Pair $frames $body) (view:graph $claim)
         (gslt:emit-computation $frames (ComputationMode $name $receiving $site $kind) $openings $bindings
            (gslt:stage-proof-reading (gslt:interp-empty) $body) $context
            (sequent $receiving $in $out $context) $children $board $profile)))
      (none (TransportPending computation-declaration $mode)))))
(= (gslt:compose-target-computation $mapping none $bindings $sequent $children $board $profile)
   (TransportPending computation-reading $sequent))

(= (gslt:compose-hypothesis $claim $context $fact $images $board $profile)
   (case (gslt:instantiate-scope $images $fact $profile)
     (((Ok $required)
       (case (gslt:index-of $required $context 1)
         (((some $slot) (gslt:append-proof-node $board (assumption $claim $slot)))
          (none (gslt:bad "the receiving context lacks a cited hypothesis" $required)))))
      ($other $other))))

(= (gslt:compose-target-rule $mapping $source (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)
     $sequent $site (fresh $old $width) $parents $ambient (ProofBoard $board $size $next $cache $bodies) $profile)
   (let* (($renaming (gslt:scope-zip (gslt:scope-name-list $old $width) (gslt:scope-name-list $next $width)))
          ($under (ImageContext $nodes $family $count $parent $names $given (gslt:append $renaming $images) $formals $observed))
          ($new (if (== $width 0) 0 $next))
          ($children (gslt:compose-children $mapping $source (gslt:image-jobs $under $parents)
                       $ambient (ProofBoard $board $size (+ $next $width) $cache $bodies) $profile)))
     (case $children
       (((Ok $after $positions)
         ; An explicit instance can mention both the caller's formals
         ; and the names opened at this visit, just like its children.
         (case (if (== (get-metatype $site) Expression)
                   (gslt:instantiate-scope (gslt:append $renaming $images) $site $profile)
                   (Ok $site))
           (((Ok $applied)
             (gslt:append-proof-node $after (inference $sequent $applied (fresh $new $width)
               (cons-atom parents (gslt:list-to-tuple $positions)) (reads) (members))))
            ($bad $bad))))
        ($other $other)))))

(= (gslt:find-proof-binding $name LNil) none)
(= (gslt:find-proof-binding $name (LCons $entry $rest))
   (case $entry
     (((binding $name $sort) (some $entry))
      ($other (gslt:find-proof-binding $name $rest)))))

(= (gslt:ordered-proof-bindings $context LNil) LNil)
(= (gslt:ordered-proof-bindings $context (LCons $name $rest))
   (LCons (gslt:get-or (gslt:find-proof-binding $name $context)
                     (gslt:bad "an open proof needs its typed declaration" $name))
          (gslt:ordered-proof-bindings $context $rest)))

(= (gslt:proof-argument-suffix $prefix LNil) LNil)
(= (gslt:proof-argument-suffix $prefix (LCons $argument $rest))
   (if (== $prefix 0) (LCons $argument $rest) (gslt:proof-argument-suffix (- $prefix 1) $rest)))

(= (gslt:proof-bound-names LNil) LNil)
(= (gslt:proof-bound-names (LCons $entry $rest))
   (let $more (gslt:proof-bound-names $rest)
     (case $entry (((binding $name $sort) (LCons $name $more)) ($other $more)))))

(= (gslt:fresh-above LNil $minimum) $minimum)
(= (gslt:fresh-above (LCons $name $rest) $minimum)
   (let* ((($empty $digits) (str:split "@" (repr $name))) ($index (parse $digits)))
     (gslt:fresh-above $rest (if (>= $index $minimum) (+ $index 1) $minimum))))

(= (gslt:attach-proof-body $prefix $key $context $claim $proof (ProofBoard $board $size $next $cache $bodies))
   (let* (($index (gslt:length $bodies))
          ($label (parse (format-args "{}Argument{}" ($prefix $index))))
          ($names (gslt:proof-bound-names (gslt:receipt-fields context $context)))
          ($definition (parameter $label 0 $context (gslt:proof-without-assumptions $claim) $proof))
          ($added (gslt:append $bodies (LCons ($key (Attached $index $names $definition)) LNil))))
     (PreparedBody $index $names (ProofBoard $board $size $next $cache $added))))

; A supplied proof and a locally abstracted computation are both open
; derivations. Transport each in its own telescope. Declaration identities
; are shared, while the ordinal numbers of cited proofs are local.
(= (gslt:abstract-proof (ProofMap $syntax $rules $images
     (ScopeBoundary $family-limit $rule-limit (ContextImages $modes $families $prefix)) $calculus)
     $key $context $source $child (ProofBoard $board $size $next $cache $bodies) $profile)
   (let* (($mapping (ProofMap $syntax $rules $images
                      (ScopeBoundary $family-limit $rule-limit (ContextImages $modes $families $prefix)) $calculus))
          ($scope (gslt:stage-context $syntax $modes $families $context))
          ($ambient (gslt:receipt-fields context $scope))
          ($names (gslt:proof-bound-names $ambient))
          ($fresh (gslt:fresh-above $names 0))
          ($root (SourceAt $child (gslt:scope-zip $names $names) LNil)))
     (case (gslt:bad-in $scope)
       (((some $bad) $bad)
        (none
         (case (gslt:compose-proof $mapping $source $root $ambient (ProofBoard LNil 0 $fresh LNil $bodies) $profile)
           (((Built (ProofBoard (LCons $last $rest) $count $allocated $local-cache $transported) $at)
             (let $body (cons-atom derivation (gslt:list-to-tuple (gslt:reverse (LCons $last $rest))))
               (gslt:attach-proof-body $prefix $key $scope (gslt:proof-sequent $last) $body
                 (ProofBoard $board $size $next $cache $transported))))
            ($bad $bad))))))))

(= (gslt:prepare-proof-body $mapping
     (SourceDerivation $nodes $instances $edges $computations $definitions) $child $facts
     (ProofBoard $board $size $next $cache $bodies) $profile)
   (let* (($key ($child $facts))
          ($current (ProofBoard $board $size $next $cache $bodies)))
     (case (gslt:lookup-type $bodies $key)
       (((some (Attached $index $names $declaration)) (PreparedBody $index $names $current))
        (none
         (case (gslt:checked-computation $computations $child)
           (((some ($openings $proof))
             (let* (($names (gslt:receipt-fields openings $openings))
                    ((some $node) (gslt:nth $nodes (- $child 1)))
                    ($context (gslt:receipt-fields context (gslt:proof-context (gslt:proof-sequent $node))))
                    ($declared (gslt:append (gslt:ordered-proof-bindings $context $names) $facts))
                    ($source (SourceDerivation $nodes $instances $edges $computations $definitions)))
               (gslt:abstract-proof $mapping $key (cons-atom context (gslt:list-to-tuple $declared))
                 $source $child $current $profile)))
            (none (TransportPending scoped-proof-body $child)))))))))

(= (gslt:map-attached-body $mapping (SourceProofs $definitions $readings) $origin $context $proof $board $profile)
   (case (gslt:definition-reading $readings $origin)
     (((some ($steps $edges $computations))
       (let* (($source (gslt:observed-derivation $proof $steps $edges $computations (SourceProofs $definitions $readings)))
              ($child (gslt:length (gslt:receipt-fields derivation $proof))))
         (gslt:abstract-proof $mapping (supplied-proof $origin) $context $source $child $board $profile)))
      (none (TransportPending attached-proof $origin)))))

(= (gslt:prepare-attached-body $mapping (SourceProofs $definitions $readings) $origin
     (ProofBoard $board $size $next $cache $bodies) $profile)
   (case (gslt:lookup-type $bodies (supplied-proof $origin))
     (((some (Attached $index $names $definition))
       (PreparedBody $index $names (ProofBoard $board $size $next $cache $bodies)))
      (none
       (case (gslt:nth $definitions $origin)
         (((some (parameter $name 0 $context $claim $body))
           (gslt:map-attached-body $mapping (SourceProofs $definitions $readings) $origin $context $body
             (ProofBoard $board $size $next $cache $bodies) $profile))
          ($other (TransportPending attached-proof $origin))))))))

(= (gslt:source-proof-use $nodes $base $site $count $parents)
   (case $parents
     (((LCons $choice (LCons $application LNil))
       (case (Pair (gslt:nth $nodes (- $choice 1)) (gslt:nth $nodes (- $application 1)))
         (((Pair (some (computed (sequent $mode proof-arguments (arguments $args) $scope) $select $token))
                 (some (inference (sequent $mode $args $result $context) $apply (fresh 0 0) $facts (reads) (members))))
           (let $origin (- $apply $base)
             (if (and (and (>= $origin 0) (< $origin $count))
                      (and (== $select (+ (+ $base $count) (* 2 $origin))) (== $site (+ $select 1))))
                 (some (AttachedUse $origin $args (gslt:receipt-fields parents $facts))) none)))
          ($other none))))
      ($other none))))

(= (gslt:compose-source-application (ProofMap $syntax $rules $images $boundary
        (ComputationImages $laws $renames $source-modes $target-modes $rewrites))
     (SourceDerivation $nodes $instances $edges $computations (SourceProofs $definitions $readings))
     $pos $claim $site $parents $names $given $ambient $board $profile)
   (let* (((some (ComputationMode BuiltinProof $mode $proof-site exact)) (gslt:computation-named $source-modes BuiltinProof))
          ($native (gslt:source-proof-use $nodes (+ $proof-site 1) $site (gslt:length $definitions)
                     (gslt:receipt-fields parents $parents)))
          ($calculus (ComputationImages $laws $renames $source-modes $target-modes $rewrites))
          ($mapping (ProofMap $syntax $rules $images $boundary $calculus))
          ($source (SourceDerivation $nodes $instances $edges $computations (SourceProofs $definitions $readings))))
     (case $native
       (((some (AttachedUse $origin $args $facts))
         (case (gslt:instantiate-scope $names (gslt:stage-term $syntax $args) $profile)
           (((Ok $operands)
             (case (gslt:prepare-attached-body $mapping (SourceProofs $definitions $readings) $origin $board $profile)
               (((PreparedBody $index $parameters $declared)
                 (case (gslt:compose-children $mapping $source (gslt:source-jobs $facts $names $given) $ambient $declared $profile)
                   (((Ok $ready $proofs)
                     (case (gslt:interpret-proof-sequent $mapping $claim $names $ambient $profile)
                       (((Ok $result) (gslt:append-body-application $calculus $index $operands $proofs $result $ready))
                        ($bad $bad))))
                    ($bad $bad))))
                ($bad $bad))))
            ($bad $bad))))
        (none (TransportPending source-application $pos))))))

(= (gslt:source-jobs LNil $names $given) LNil)
(= (gslt:source-jobs (LCons $pos $rest) $names $given)
   (LCons (SourceAt $pos $names $given) (gslt:source-jobs $rest $names $given)))

; Match the receiving application against the source premise port. The
; application's proof argument and its hypothesis proofs are separate uses.
(= (gslt:compose-proof-parameter (ProofMap $syntax $rules $proofs $boundary $calculus)
     (SourceDerivation $source-nodes $instances $edges $computations $definitions)
     (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)
     $sequent $raw-args $application $ambient $board $profile)
   (let (some (inference $use $site $fresh $parents $reads $members)) (gslt:nth $nodes (- $application 1))
     (case (gslt:receipt-fields parents $parents)
       (((LCons $capability $hypotheses)
         (let* (((some (assumption $grant $slot)) (gslt:nth $nodes (- $capability 1)))
                ((some (hypothesis $family-id $mode $captured $unit)) (gslt:sequent-hypothesis $grant $slot))
                ($port (+ (- $family-id $family) 1))
                ($prefix (gslt:length (gslt:receipt-fields proof-binding $captured)))
                ($image (ImageContext $nodes $family $count $parent $names $given $images $formals $observed))
                ($mapping (ProofMap $syntax $rules $proofs $boundary $calculus))
                ($source (SourceDerivation $source-nodes $instances $edges $computations $definitions)))
           (case (gslt:scope-citation $edges $parent $port)
             (((some (PremiseProof $child $opened $changes))
               (let $binders (gslt:receipt-fields openings $opened)
                 (case (gslt:scope-hypotheses (gslt:receipt-fields changes $changes))
                   (((Ok $facts)
                     (case (gslt:instantiate-scope $images $raw-args $profile)
                       (((Ok $actual)
                         (let $args (gslt:proof-argument-suffix $prefix (gslt:receipt-fields arguments $actual))
                           (if (and (== (gslt:length $args) (gslt:length $binders))
                                    (== (gslt:length $facts) (gslt:length $hypotheses)))
                               (gslt:compose-body-use $mapping $source $child $facts
                                 (gslt:append (gslt:scope-zip $binders $args) $names)
                                 (gslt:image-jobs $image $hypotheses) $sequent $ambient $board $profile)
                               (gslt:bad "the proof argument needs the source binder and hypothesis ports" $port))))
                        ($bad $bad))))
                    ($bad $bad)))))
              (none (gslt:bad "the proof argument cites no source premise" $port))))))
        ($other (gslt:bad "a proof application needs its binding occurrence" $use))))))

; A path or conditional equality can observe the representative or
; depend on a hypothesis. Substitute the receiving arguments in its
; derivation and let target replay check that particular use. Only
; equations independent of premise choices are candidates for a
; reusable abstract proof. The recipient checks their substitution law.
(= (gslt:unconditional-edges LNil) True)
(= (gslt:unconditional-edges (LCons $edge $rest))
   (case $edge
     (((symmetry $term $proof) (gslt:unconditional-edges (LCons $proof $rest)))
      ((structural $term) (gslt:unconditional-edges $rest))
      (($action $rule $address $term) (gslt:unconditional-edges $rest))
      ($other False))))

(= (gslt:reusable-equality $claim)
   (case $claim
     (((scope $sorts $body) (gslt:reusable-equality $body))
      ((prove $sort $a = $b $proof) (gslt:unconditional-edges (gslt:receipt-fields witness $proof)))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body)) (gslt:reusable-equality $body))
          (none False)))))))

(= (gslt:compose-body-use (ProofMap $syntax $rules $proofs $boundary $calculus)
     (SourceDerivation $nodes $steps $edges $computations $definitions)
     $child $facts $names $hypotheses $sequent $ambient $board $profile)
   (let* (($mapping (ProofMap $syntax $rules $proofs $boundary $calculus))
          ($source (SourceDerivation $nodes $steps $edges $computations $definitions))
          ($claim (gslt:receiving-proof-sequent $calculus $sequent))
          ($general (case (gslt:checked-computation $computations $child)
                      (((some ($openings (proof-graph $citations $root))) (gslt:reusable-equality $root))
                       ($other False)))))
     (if $general
         (gslt:attach-computation-use $mapping $source $child $facts $names $hypotheses $claim $ambient $board $profile)
         (gslt:check-graft $claim
           (gslt:compose-proof $mapping $source (SourceAt $child $names (gslt:scope-zip $facts $hypotheses))
             $ambient $board $profile)))))

(= (gslt:attach-computation-use (ProofMap $syntax $rules $proofs $boundary $calculus)
     $source $child $facts $names $hypotheses $claim $ambient $board $profile)
   (let $mapping (ProofMap $syntax $rules $proofs $boundary $calculus)
      (case (gslt:compose-children $mapping $source $hypotheses $ambient $board $profile)
       (((Ok $with-hypotheses $parents)
         (case (gslt:prepare-proof-body $mapping $source $child $facts $with-hypotheses $profile)
           (((PreparedBody $index $parameters $ready)
             (case (gslt:computation-arguments $names $parameters)
                 (((Ok $args)
                   (gslt:append-body-application $calculus $index
                     (cons-atom arguments (gslt:list-to-tuple $args)) $parents
                     $claim $ready))
                  ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (gslt:append-body-application (ComputationImages $laws $renames $source $target $rewrites)
     $index $arguments $hypotheses (sequent $mode $input $output $context) $board)
   (let* (((some (ComputationMode BuiltinProof $base-mode $base-site exact))
            (gslt:computation-named $target BuiltinProof))
          ($local-mode (+ (+ $base-mode 1) $index))
          ($local-site (+ (+ $base-site 1) $index))
          ((Built $selected $choice)
            (gslt:append-proof-node $board (computed
              (sequent $local-mode proof-arguments (arguments $arguments) $context) (ProofChoice $index) 0)))
          ((Built $applied $application)
            (gslt:append-proof-node $selected (inference
              (sequent $local-mode $arguments (arguments $input $output) $context) $local-site
              (fresh 0 0) (cons-atom parents (gslt:list-to-tuple $hypotheses)) (reads) (members)))))
     (gslt:append-proof-node $applied
       (inference (sequent $mode $input $output $context) (ProofReturn $index)
         (fresh 0 0) (parents $choice $application) (reads) (members)))))

(= (gslt:compose-image-application $mapping $source (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)
     $sequent $citations $ambient $board $profile)
   (let $image (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)
     (case $citations
       (((LCons $choice (LCons $application LNil))
         (case (gslt:nth $nodes (- $choice 1))
           (((some (computed (sequent $mode proof-arguments (arguments $args) $context) $site $slot))
             (gslt:compose-proof-parameter $mapping $source $image $sequent $args $application $ambient $board $profile))
            ($other (gslt:check-graft $sequent
                      (gslt:compose-application $mapping $source $image $citations $ambient $board $profile))))))
        ($other (gslt:check-graft $sequent
                  (gslt:compose-application $mapping $source $image $citations $ambient $board $profile)))))))

(= (gslt:compose-application (ProofMap $syntax $rules $proofs (ScopeBoundary $family-limit $rule-limit $contexts) $calculus)
     (SourceDerivation $source-nodes $instances $edges $computations $definitions)
     (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)
     (LCons $capability $rest) $ambient $board $profile)
   (let* (((some (assumption $claim $slot)) (gslt:nth $nodes (- $capability 1)))
          ((some $fact) (gslt:sequent-hypothesis $claim $slot))
          ($port (+ (- (gslt:hypothesis-family $fact) $family) 1))
          ((some (PremiseProof $child $openings $changes)) (gslt:scope-citation $edges $parent $port))
          ($needs (gslt:receipt-fields openings $openings))
          ($mapping (ProofMap $syntax $rules $proofs (ScopeBoundary $family-limit $rule-limit $contexts) $calculus))
          ($source (SourceDerivation $source-nodes $instances $edges $computations $definitions))
          ($image (ImageContext $nodes $family $count $parent $names $given $images $formals $observed)))
     (if (== $needs LNil)
         (gslt:compose-premise $mapping $source $image $port LNil (gslt:image-jobs $image $rest) $ambient $board $profile)
         (let* (((LCons $operands $hypotheses) $rest)
                ((some (inference (sequent $mode (arguments $tuple) $output $ctx) $rule $fresh (parents) (reads) (members)))
                 (gslt:nth $nodes (- $operands 1))))
           (if (== $rule $rule-limit)
               (case (gslt:instantiate-scope $images $tuple $profile)
                 (((Ok $values)
                   (gslt:compose-premise $mapping $source $image $port (gslt:receipt-fields arguments $values)
                     (gslt:image-jobs $image $hypotheses) $ambient $board $profile))
                  ($other $other)))
               (gslt:bad "a scoped premise lacks its binder operands" $operands))))))

(= (gslt:compose-premise $mapping (SourceDerivation $nodes $instances $edges $computations $definitions)
     (ImageContext $proof $family $count $parent $names $given $images $formals $observed) $port $args $hypotheses $ambient $board $profile)
   (case (gslt:scope-citation $edges $parent $port)
     (((some (PremiseProof $child $opened $changes))
       (let* (($binders (gslt:receipt-fields openings $opened))
              ($requirements (gslt:scope-hypotheses (gslt:receipt-fields changes $changes))))
         (case $requirements
           (((Ok $facts)
             (if (and (== (gslt:length $binders) (gslt:length $args)) (== (gslt:length $facts) (gslt:length $hypotheses)))
                 (gslt:compose-proof $mapping (SourceDerivation $nodes $instances $edges $computations $definitions)
                   (SourceAt $child (gslt:append (gslt:scope-zip $binders $args) $names)
                                    (gslt:append (gslt:scope-zip $facts $hypotheses) $given))
                   $ambient $board $profile)
                 (gslt:bad "the premise application has a different frame" ($opened $changes))))
            ($other $other)))))
      (none (gslt:bad "the source occurrence has no such premise position" ($parent $port))))))

(= (gslt:proof-body-declarations LNil) LNil)
(= (gslt:proof-body-declarations (LCons ($key (Attached $index $names $declaration)) $rest))
   (LCons $declaration (gslt:proof-body-declarations $rest)))

(= (gslt:resolve-application-sites $base LNil) LNil)
(= (gslt:resolve-application-sites $base (LCons $node $rest))
   (let $tail (gslt:resolve-application-sites $base $rest)
     (case $node
       (((computed $sequent (ProofChoice $index) $witness)
         (LCons (computed $sequent (+ $base (* 2 $index)) $witness) $tail))
        ((inference $sequent (ProofReturn $index) $fresh $parents $reads $members)
         (LCons (inference $sequent (+ (+ $base (* 2 $index)) 1) $fresh $parents $reads $members) $tail))
        ($other (LCons $other $tail))))))

(= (gslt:close-proof-board $calculus LNil $nodes $root) (ProofAt $nodes $root))
(= (gslt:close-proof-board (ComputationImages $laws $renames $source $target $rewrites)
     (LCons $body $rest) $nodes $root)
   (let* (((some (ComputationMode BuiltinProof $mode $site exact)) (gslt:computation-named $target BuiltinProof))
          ($definitions (gslt:proof-body-declarations (LCons $body $rest)))
          ($base (+ (+ $site 1) (gslt:length $definitions))))
     (ProofWithBodies $definitions (gslt:resolve-application-sites $base $nodes) $root)))

; In a closed inference table every row already has all its arguments.
; Keep its source position even if a later rule drops a premise or two
; conclusions acquire the same image. Scoped and computed proofs must
; instead be opened at their uses in the receiving derivation.
(= (gslt:inference-order LNil $pos $jobs) (gslt:reverse $jobs))
(= (gslt:inference-order (LCons $node $rest) $pos $jobs)
   (case $node
     (((inference $claim $_ (fresh $_ 0) $_ (reads) (members))
       (if (== (gslt:proof-context $claim) (context))
           (gslt:inference-order $rest (+ $pos 1) (LCons (SourceAt $pos LNil LNil) $jobs))
           LNil))
      ($other LNil))))

; Source and target share the outer telescope. Fresh names introduced by
; an image start above every caller binding, including sparse indices.
(= (gslt:compose-in-context (ProofMap $syntax $rules $proofs $boundary $calculus)
     (SourceDerivation $nodes $steps $edges $computations $definitions) $ambient $profile)
   (let* (($mapping (ProofMap $syntax $rules $proofs $boundary $calculus))
          ($source (SourceDerivation $nodes $steps $edges $computations $definitions))
          ($start (gslt:fresh-above (gslt:proof-bound-names $ambient) 0))
          ($initial (ProofBoard LNil 0 $start LNil LNil))
          ($order (gslt:inference-order $nodes 1 LNil)))
     (case (gslt:compose-children $mapping $source $order $ambient $initial $profile)
       (((Ok $prepared $_)
         (case (gslt:compose-proof $mapping $source (SourceAt (gslt:length $nodes) LNil LNil)
                   $ambient $prepared $profile)
           (((Built (ProofBoard $board $count $next $cache $bodies) $root)
             (gslt:close-proof-board $calculus $bodies (gslt:reverse $board) $root))
            ($other $other))))
        ($bad $bad)))))

(= (gslt:compose-source-proof $mapping $source $profile)
   (gslt:compose-in-context $mapping $source LNil $profile))
