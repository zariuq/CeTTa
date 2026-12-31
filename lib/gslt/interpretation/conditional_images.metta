; Interpret a guarded declaration by a derivation under typed premises.
; Each proof hypothesis has the position of its source premise.

(= (gslt:as-path-premise $premise)
   (case $premise
     (((step $s $t) (path $s $t))
      ((scoped $names $type $s $t) (scoped-path $names $type $type $s $t))
      ((allof $coll $x $body) (allof $coll $x (gslt:as-path-premise $body)))
      ($other $other))))

(= (gslt:as-path-premises LNil) LNil)
(= (gslt:as-path-premises (LCons $premise $rest))
   (LCons (gslt:as-path-premise $premise) (gslt:as-path-premises $rest)))

; Close the entire obligation in one substitution. Parameter names can
; occur in later domains and inside compound sorts as well as in terms.
(= (gslt:rigid-formals $rule $env LNil) (Pair LNil LNil))
(= (gslt:rigid-formals $rule $env (LCons ($name $type) $rest))
   (let* (((Pair $args $values) (gslt:rigid-formals $rule $env $rest))
          ($scope (gslt:get-or (gslt:premise-dependencies $rule $name) LNil))
          ($domain (gslt:edit-type $env 0 (gslt:spine-type $scope $type))))
     (Pair (LCons (token (gslt:transform-metavariable $name)) $args)
           (LCons (gslt:free-object $domain $name) $values))))

(= (gslt:guarded-open-rule (Instance $sort $from $to $goals $schema))
   (OpenRule $sort $from $to $goals $schema))
(= (gslt:guarded-open-rule (EquationInstance $type $views $from $to $goals $schema))
   (OpenRule (gslt:transform-type $type) $from $to $goals $schema))

; Instantiate the source formals rigidly before mapping them. All the
; operands of a condition share the instance chosen at this source site.
(= (classes:assumptions $map LNil) LNil)
(= (classes:assumptions $map (LCons $goal $rest))
   (LCons (classes:condition $map $goal) (classes:assumptions $map $rest)))

; A private witness belongs to one member of an each premise. A rigid
; instance of the whole rule cannot supply it as a closed assumption.
(= (classes:without-private $term)
   (if (== (get-metatype $term) Expression)
       (gslt:all-fields classes:without-private (gslt:tuple-list $term))
       (not (classes:private $term))))

(= (classes:boundary $map $rule $direction $profile)
   (let* (((Operands $assumptions $type $left $right) (classes:operands rigid $rule))
          ($given (classes:assumptions $map (gslt:receipt-fields premises $assumptions)))
          ($before (gslt:stage-written-term $map $left))
          ($after (gslt:stage-written-term $map $right))
          ($judgment (prove (gslt:stage-sort $map $type) $before $direction $after)))
     (case (gslt:bad-in ($given $judgment))
       ((none (if (gslt:all-fields classes:without-private $given)
                  (gslt:normalize-equation-term
                    (obligation (gslt:tagged premises $given) $judgment) 0 $profile)
                  (gslt:bad "the image arguments need a closed substitution" $given)))
        ((some $bad) $bad)))))

; The endpoint, formal names and ordered premises come from the
; declaration. A supplied witness cannot change any of those fields.
(= (gslt:open-proof infer $program $label $names $given $claim $profile $mode)
   (gslt:derive-rule-image $program $label $names $given $claim $profile))
(= (gslt:open-proof (by $op $witness) $program $label $names $given
     (prove $type $left $_ $right) $profile $mode)
   (let $open (schematic (gslt:tagged parameters $names) $given)
     (case (gslt:replay-under $program $label $open (prove $type $left $op $right $witness) $profile)
       (((Ok $claim) (if (== $mode steps) (gslt:one-step-image $claim) (Ok $claim)))
        ($bad $bad)))))

(= (gslt:check-open-rule $source $mode $map $program $direction $rule $profile)
   (let (OpenRule $_ $_2 $_3 $_4 (rewrite $label $context $premises $_5 $_6 $_7)) $rule
     (case (classes:boundary $map $rule $direction $profile)
       (((Ok (obligation $given $claim))
         ; A nullary object can print as its head after normalization.
         ; The proof reader always expects an explicit premise list.
         (let* (($names (gslt:inference-names $context))
                ($fields (if (== $given premises) (premises) $given)))
           (case (gslt:open-proof $source $program $label $names $fields $claim $profile $mode)
             (((Ok $proof) (Ok (ConditionalImage $label $names (gslt:grades $premises) $proof)))
              ($bad $bad)))))
        ($bad $bad)))))

(= (gslt:check-open-rules $source $mode $map $program $direction LNil $profile) (Ok LNil))
(= (gslt:check-open-rules $source $mode $map $program $direction (LCons $rule $rest) $profile)
   (case (gslt:check-open-rule $source $mode $map $program $direction (gslt:guarded-open-rule $rule) $profile)
     (((Ok $image)
       (case (gslt:check-open-rules $source $mode $map $program $direction $rest $profile)
         (((Ok $more) (Ok (LCons $image $more))) ($bad $bad))))
      ($bad $bad))))

(= (gslt:conditional-images $choice $mode $map $source $program ($tag ($kind $label $types $premises $lhs $rhs $binding)) $profile)
   (let* (($conditions (if (== $mode paths) (gslt:as-path-premises $premises) $premises))
          ($direction (if (== $kind equation) = (if (== $mode steps) ~> ~>*)))
          ($rule ($kind $label $types $conditions $lhs $rhs $binding))
          ($forms (case $source
            (((FrameSource $target) (gslt:tuple-list (collapse (gslt:rewrite-reading obligation $target $rule))))
             ($_ (classes:source-rows $source ($tag $rule)))))))
     (if (== $forms LNil) (TransportPending rule-reading $label)
         (gslt:check-open-rules $choice $mode $map $program $direction $forms $profile))))

(= (gslt:derive-conditional-image $mode $map $source $program $decl $profile)
   (case (gslt:conditional-images infer $mode $map $source $program $decl $profile)
     (((Ok $images) (some $images)) ($_ none))))

; A conditional rule can occur inside an operation context. Keep the
; open collection and its guards together for the declaration-class test.
; Only the resulting relative addresses are used at a concrete firing.

(= (gslt:first-changed-field (LCons $x $xs) (LCons $y $ys))
   (if (== $x $y) (gslt:first-changed-field $xs $ys) (some (Pair $x $y))))
(= (gslt:first-changed-field LNil $ys) none)
(= (gslt:first-changed-field (LCons $x $xs) LNil) none)

; Check the actual emitted port. Formation can suppress a raw permission.
(= (gslt:guard-port-emitted $program $line)
   (> (str:find-index (str:concat "\n" $line) $program) -1))

(= (gslt:guard-emitted-frames $target $program LNil) LNil)
(= (gslt:guard-emitted-frames $target $program
       (LCons (rewrite $name $types $ps $l $r $binding) $rest))
   (let* (($rule (rewrite $name $types $ps $l $r $binding))
          ($tail (gslt:guard-emitted-frames $target $program $rest)))
     (case (gslt:context-readings $target $rule)
       (((Readings (LCons $frame LNil) LNil)
         (case (gslt:focus-context (inhabitant:constant-sorts (gslt:language-terms $target) LNil)
                   (if (stage:with-laws $program) "redex" "focus") $target $name $frame equational)
           (((gslt:bad $_ $_2) $tail)
            ($line (if (gslt:guard-port-emitted $program $line) (LCons $frame $tail) $tail)))))
        ($other $tail)))))

; Fixed ordinary fields retain their addresses. A binder body needs a
; scope action, and a collection member needs a concrete occurrence.
(= (gslt:guard-permitted (GuardPorts $kind $terms $frames $program) $head $i $field)
   (case $field
     (((psimple $name $type)
       (if (== $kind rewrite)
           (gslt:context-port $frames $head $i)
           (and (stage:with-laws $program)
                (price:has $program (gslt:format "in.{}.{}" (repr $head) $i)))))
      ($other False))))

; All differences must be occurrences of the very same inner pair.
; Test a whole occurrence before descending so the paths are disjoint.
(= (gslt:guard-cover (GuardPorts $kind $terms $frames $program) $pair $x $y $path)
   (if (== $pair (Pair $x $y))
       (some (LCons (gslt:reverse $path) LNil))
       (case (Pair $x $y)
         (((Pair (apply $head $xs) (apply $head $ys))
           (case (gslt:find-rule $head $terms)
             (((some (grule $head $sort $params $algebra $representation))
               (if (== (gslt:bare-carrier (grule $head $sort $params $algebra $representation)) none)
                   (gslt:guard-fields (GuardPorts $kind $terms $frames $program) $pair
                     $head 0 $params $xs $ys $path)
                   none))
              ($other none))))
          ($other none)))))

(= (gslt:guard-fields $ports $pair $head $i $params $xs $ys $path)
   (case (Fields $params $xs $ys)
     (((Fields LNil LNil LNil) (some LNil))
      ((Fields (LCons $p $ps) (LCons $x $as) (LCons $y $bs))
       (let $here (if (== $x $y) (some LNil)
                      (if (gslt:guard-permitted $ports $head $i $p)
                          (gslt:guard-cover $ports $pair $x $y (LCons $i $path))
                          none))
         (case $here
           (((some $front)
             (case (gslt:guard-fields $ports $pair $head (+ $i 1) $ps $as $bs $path)
               (((some $back) (some (gslt:append $front $back))) (none none))))
            (none none)))))
      ($other none))))

; A candidate for the inner rule is a proposal. At each source reading
; the same hypotheses must justify every selected place, and filling
; precisely those places must give the whole mapped result.
(= (classes:inside $given $a $b LNil) False)
(= (classes:inside $given $a $b (LCons (obligation $ps (prove $_ $x $_2 $y)) $rest))
   (if (gslt:alpha-eq (boundary $given $a $b) (boundary $ps $x $y)) True
       (classes:inside $given $a $b $rest)))

(= (classes:covered $inner $given $lhs $rhs LNil) (gslt:alpha-eq $lhs $rhs))
(= (classes:covered $inner $given $lhs $rhs (LCons $path $rest))
   (case (Pair (gslt:equation-place $lhs $path 0 LNil) (gslt:equation-place $rhs $path 0 LNil))
     (((Pair (EquationPlace $x 0 $frames) (EquationPlace $y 0 $_))
       (and (classes:inside $given $x $y $inner)
            (classes:covered $inner $given (gslt:fill-equation-place $frames $y) $rhs $rest)))
      ($_2 False))))

(= (classes:every $inner $places LNil) True)
(= (classes:every $inner $places (LCons (obligation $ps (prove $_ $lhs $_2 $rhs)) $rows))
   (and (classes:covered $inner $ps $lhs $rhs $places) (classes:every $inner $places $rows)))

(= (classes:boundaries $map $profile LNil) (some LNil))
(= (classes:boundaries $map $profile (LCons $row $rows))
   (case (classes:boundary $map (gslt:guarded-open-rule $row) ~> $profile)
     (((Ok $claim)
       (case (classes:boundaries $map $profile $rows)
         (((some $more) (some (LCons $claim $more))) (none none))))
      ($_ none))))

(= (classes:uses $mode $map $source $profile ($tag ($kind $label $types $ps $lhs $rhs $scope)))
   (let* (($guards (if (== $mode paths) (gslt:as-path-premises $ps) $ps))
          ($rule ($kind $label $types $guards $lhs $rhs $scope)))
     (classes:boundaries $map $profile (classes:source-rows $source ($tag $rule)))))

(= (classes:through (Through $map $source $decl $profile) $mode $target $projected $places)
   (case (classes:uses $mode $map $source $profile $decl)
     (((some (LCons $row $rest))
       (case (classes:uses $mode (gslt:interp-empty) (SourceReading $target LNil) $profile $projected)
         (((some $inner) (classes:every $inner $places (LCons $row $rest)))
          (none False))))
      ($_ False))))

; Any nonempty cover must cover the first difference. Try its possible
; roots from the outside in, checking each against both whole patterns.
(= (gslt:guard-inside (GuardSearch $through $mode $target $program $candidate $mapped $ports) $x $y)
   (case (Pair $x $y)
     (((Pair (apply $head $xs) (apply $head $ys))
       (case (gslt:first-changed-field $xs $ys)
         (((some (Pair $a $b))
           (let* ((($tag ($kind $label $types $premises $lhs $rhs $scope)) $mapped)
                  ($places (gslt:guard-cover $ports (Pair $a $b) $lhs $rhs LNil))
                  ($image (case $places
                    (((some (LCons $first $rest))
                      (if (or (== $kind equation) (or (not (== $mode steps)) (== $rest LNil)))
                          (case (gslt:guarded-target $mode $target $program $candidate
                                  ($tag ($kind $label $types $premises $a $b $scope)))
                            (((some (GuardedImage $label $name $grades (LCons LNil LNil)))
                              (if (classes:through $through $mode $target
                                    ($tag ($kind $label $types $premises $a $b $scope)) (LCons $first $rest))
                                  (some (GuardedImage $label $name $grades (LCons $first $rest))) none))
                             ($other none)))
                          none))
                     ($other none)))))
             (case $image
               ((none (gslt:guard-inside (GuardSearch $through $mode $target $program $candidate
                                           $mapped $ports) $a $b))
                ($found $found)))))
          (none none))))
      ($other none))))

(= (gslt:contextual-image $through $mode $target $program $candidate $mapped)
   (let* ((($tag ($kind $label $types $premises $lhs $rhs $scope)) $mapped)
          ((language $name $sorts $terms $laws $rules) $target))
     (case (gslt:guarded-declaration-text $target $candidate $mapped)
       (((Ok $text)
         (let* (($frames (if (== $kind rewrite)
                             (gslt:guard-emitted-frames $target $program $rules)
                             LNil))
                ($ports (GuardPorts $kind $terms $frames $program)))
           (gslt:guard-inside (GuardSearch $through $mode $target $program $candidate $mapped $ports) $lhs $rhs)))
        ($other none)))))

; Substitute proof arguments at their ordered citations.
(= (gslt:discharge-members $given $sorts $claim)
   (let* ((($tag $fields) (decons-atom $claim))
          (($carrier $members) (decons-atom $fields)))
     (gslt:tagged each-proof (gslt:discharge-premises $given $sorts (gslt:tuple-list $members)))))

(= (gslt:proof-arguments $given)
   (case $given (((RuleInputs $args $_) $args) ($list $list))))

(= (gslt:discharge-premise $given $claim)
   (gslt:inside-premise $given LNil LNil declared $claim))

; Local domains identify the scope of an edge citation. Only the
; caller's additional domains are prefixed to a newly proved guard.
(= (gslt:inside-premise $given $outer $local $mode $claim)
   (case $claim
     (((hypothesis $index)
       (gslt:get-or (gslt:nth (gslt:proof-arguments $given) (- $index 1))
         (gslt:bad "no proof argument at the cited premise" $index)))
      ((scope $sorts $body)
       (let $types (gslt:append $local (gslt:receipt-fields sorts $sorts))
         (scope $sorts (gslt:inside-premise $given $outer $types $mode $body))))
      ((compatible $body)
       (view:send compatible (gslt:inside-premise $given $outer $local compatible $body)))
      ((prove $sort $a $op $b $witness)
       (prove $sort $a $op $b (gslt:discharge-witness $given $outer $local $mode $op $witness)))
      ((step $sort $a $b $witness)
       (step $sort $a $b (gslt:discharge-witness $given $outer $local $mode ~> $witness)))
      ((member-at $carrier $index) (member-proof $index))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (gslt:rebind $head (gslt:inside-premise $given $outer $local $mode $body)))
          (none
           (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
               (if (== (car-atom $claim) each-at)
                   (gslt:discharge-members $given $outer $claim)
                   $claim)
               $claim))))))))

; A source hypothesis already carries the scope of its caller.
; A new premise proved at the receiving root needs the additional
; binders of the context in which the image is placed.
(= (gslt:close-premise LNil $proof) $proof)
(= (gslt:close-premise (LCons $sort $rest) $proof)
   (let $inner (gslt:close-premise $rest $proof)
     (case $inner
       (((scope $sorts $body)
         (scope (gslt:prepend-field sorts (gslt:prepend-field $sort (cdr-atom $sorts))) (lam $body)))
        ($other (scope (sorts $sort) (lam $inner)))))))

(= (gslt:discharge-use $given $sorts $claim)
   (case $claim
     (((hypothesis $_) (gslt:discharge-premise $given $claim))
      ((matched $choice $body) (matched $choice (gslt:discharge-use $given $sorts $body)))
      ((member-at $_2 $index) (member-proof $index))
      ($_3 (let $head (if (and (== (get-metatype $claim) Expression) (not (== $claim ()))) (car-atom $claim) none)
            (case $head
              ((each-at (gslt:discharge-members $given $sorts $claim))
               (each-proof
                (gslt:tagged each-proof (gslt:discharge-premises $given $sorts
                  (gslt:tuple-list (cdr-atom $claim)))))
               (premises
                (gslt:tagged premises (gslt:discharge-premises $given $sorts
                  (gslt:tuple-list (cdr-atom $claim)))))
               ($_4 (let $proof (gslt:inside-premise $given $sorts $sorts declared $claim)
                     (if (gslt:member $head (LCons step (LCons prove (LCons compatible (LCons scope (LCons fact LNil))))))
                         (gslt:close-premise $sorts $proof) $proof))))))))))

(= (gslt:discharge-premises $given $sorts LNil) LNil)
(= (gslt:discharge-premises $given $sorts (LCons $node $rest))
   (LCons (gslt:discharge-use $given $sorts $node) (gslt:discharge-premises $given $sorts $rest)))

(= (gslt:discharge-edge $given $outer $local $mode $edge)
   (case $edge
     (((symmetry $value $body)
       (symmetry $value (gslt:discharge-edge $given $outer $local $mode $body)))
      ((step $_ $_2 $_3 $_4) (gslt:inside-premise $given $outer $local $mode $edge))
      (($action $label $address $value $premises)
       (let $conditions (gslt:tagged premises (gslt:discharge-premises $given $outer
                 (gslt:receipt-fields premises $premises)))
         (gslt:prepend-field $action ($label $address $value $conditions))))
      ($other (gslt:inside-premise $given $outer $local $mode $other)))))

; A hypothesis used as an edge contributes its actual segments. A
; guard still refers to the shared proof. The two uses can coexist.
(= (gslt:cited-segment $ref LNil) (gslt:bad "no earlier movement at this citation" $ref))
(= (gslt:cited-segment $ref (LCons ($_ (ProofUses $path $step $image $_2)) $rest))
   (if (== $ref $path) $image
     (if (== $step (Ok $ref))
         (gslt:get-or (gslt:raw-step-reading $image) (gslt:bad "expected one step" $ref))
         (gslt:cited-segment $ref $rest))))

(= (gslt:edge-argument $given $index)
   (let $proof (gslt:discharge-premise $given (hypothesis $index))
     (case (Pair $proof $given)
       (((Pair (proof-ref $i) (RuleInputs $_ (RuleImagesWithCitations $_2 $table)))
         (gslt:cited-segment (proof-ref $i) $table))
        ($other $proof)))))

; A path contains complete step or equation claims. A proper step
; contains its own raw edges. Only an actual single firing can fill
; a step citation, even when a whole path was supplied.
(= (gslt:insert-step $op $type $x $y $w $tail)
   (case $op
     ((~>* (LCons (prove $type $x ~> $y $w) $tail))
      (~> (gslt:append (gslt:receipt-fields witness $w) $tail))
      ($_ (LCons (gslt:bad "a step cannot fill an equation" $op) $tail)))))

(= (gslt:insert-movement $op $part $tail)
   (case $part
     (((prove $t $x ~>* $y $w)
       (if (== $op ~>*) (gslt:append (gslt:receipt-fields witness $w) $tail)
         (case (gslt:raw-step-reading $part)
           (((some $step) (gslt:insert-movement $op $step $tail))
            (none (LCons (gslt:bad "a path does not supply a proper step" $part) $tail))))))
      ((step $t $x $y $w) (gslt:insert-step $op $t $x $y $w $tail))
      ((prove $t $x ~> $y $w) (gslt:insert-step $op $t $x $y $w $tail))
      ($bad (LCons (gslt:bad "expected a movement premise" $bad) $tail)))))

(= (gslt:open-segment $given $outer $local $index)
   (case (lift:open (gslt:edge-argument $given $index))
     (((Opened $domains $part)
       (if (or (== $domains $local) (== $domains LNil)) $part
         (if (== $domains $outer)
             (gslt:shift-free (- (gslt:length $local) (gslt:length $outer)) 0 $part)
             (gslt:bad "a movement premise must have the caller's scope" $domains))))
      ($bad $bad))))

(= (gslt:discharge-edges $given $outer $local $mode $op LNil) LNil)
(= (gslt:discharge-edges $given $outer $local $mode $op (LCons $edge $rest))
   (let $tail (gslt:discharge-edges $given $outer $local $mode $op $rest)
     (case $edge
       (((hypothesis $i)
         (case (gslt:open-segment $given $outer $local $i)
           (((compatible $proof)
             (if (== $mode compatible) (gslt:insert-movement $op (view:segments read $proof) $tail)
                 (LCons (gslt:bad "a compatible proof needs a compatible observation" $proof) $tail)))
            ($plain (gslt:insert-movement $op $plain $tail)))))
        ($other (LCons (gslt:discharge-edge $given $outer $local $mode $edge) $tail))))))

(= (gslt:discharge-witness $given $outer $local $mode $op $witness)
   (gslt:tagged witness (gslt:discharge-edges $given $outer $local $mode $op
     (gslt:receipt-fields witness $witness))))

(= (gslt:conditional-use $map $laws $rules (ConditionalImage $label $formals $grades $claim)
     $source $address $ambient $premises $profile)
   (case (gslt:equation-place $source (gslt:context-path $address) $ambient LNil)
     (((EquationPlace $part $depth $frames)
       (case (gslt:map-guard-premises $map $laws $rules LNil $grades (gslt:receipt-fields premises $premises) $profile)
         (((Ok $images) (Ok (RuleApplication (RuleImage $label $formals $claim) (RuleInputs $images $rules) $depth)))
          ($bad $bad))))
      ($bad $bad))))
