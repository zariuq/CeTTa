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
     (Pair (LCons (token (gslt:transform-metavariable $name $rule)) $args)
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

(= (classes:boundary $map $rule $direction $profile)
   (let* (((Operands $assumptions $type $left $right) (classes:operands rigid $rule))
          ($given (classes:assumptions $map (gslt:receipt-fields premises $assumptions)))
          ($before (gslt:stage-written-term $map $left))
          ($after (gslt:stage-written-term $map $right))
          ($judgment (prove (gslt:stage-sort $map $type) $before $direction $after)))
     (case (gslt:bad-in ($given $judgment))
       ((none (gslt:normalize-equation-term
                (obligation (cons-atom premises (gslt:list-to-tuple $given)) $judgment) 0 $profile))
        ((some $bad) $bad)))))

; The endpoint, formal names and ordered premises come from the
; declaration. A supplied witness cannot change any of those fields.
(= (gslt:open-proof infer $program $label $names $given $claim $profile $mode)
   (gslt:derive-rule-image $program $label $names $given $claim $profile))
(= (gslt:open-proof (by $op $witness) $program $label $names $given
     (prove $type $left $_ $right) $profile $mode)
   (let $open (schematic (cons-atom parameters (gslt:list-to-tuple $names)) $given)
     (case (gslt:replay-under $program $label $open (prove $type $left $op $right $witness) $profile)
       (((Ok $claim) (if (== $mode steps) (gslt:one-step-image $claim) (Ok $claim)))
        ($bad $bad)))))

(= (gslt:check-open-rule $source $mode $map $program $direction $rule $profile)
   (let (OpenRule $_ $_ $_ $_ (rewrite $label $context $premises $_ $_ $_)) $rule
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

(= (gslt:guard-emitted-frames $program LNil) LNil)
(= (gslt:guard-emitted-frames $program (LCons $frame $rest))
   (let $tail (gslt:guard-emitted-frames $program $rest)
     (if (gslt:guard-port-emitted $program $frame) (LCons $frame $tail) $tail)))

; Fixed ordinary fields retain their addresses. A binder body needs a
; scope action, and a collection member needs a concrete occurrence.
(= (gslt:guard-permitted (GuardPorts $kind $terms $frames $program) $head $i $field)
   (case $field
     (((psimple $name $type)
       (if (== $kind rewrite)
           (gslt:context-port $frames $head $i)
           (gslt:guard-port-emitted $program
             (gslt:transform-congruence-ports LNil $head $i (LCons $field LNil) ""))))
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
(= (classes:inside $given $a $b (LCons (obligation $ps (prove $_ $x $_ $y)) $rest))
   (if (gslt:alpha-eq (boundary $given $a $b) (boundary $ps $x $y)) True
       (classes:inside $given $a $b $rest)))

(= (classes:covered $inner $given $lhs $rhs LNil) (gslt:alpha-eq $lhs $rhs))
(= (classes:covered $inner $given $lhs $rhs (LCons $path $rest))
   (case (Pair (gslt:equation-place $lhs $path 0 LNil) (gslt:equation-place $rhs $path 0 LNil))
     (((Pair (EquationPlace $x 0 $frames) (EquationPlace $y 0 $_))
       (and (classes:inside $given $x $y $inner)
            (classes:covered $inner $given (gslt:fill-equation-place $frames $y) $rhs $rest)))
      ($_ False))))

(= (classes:every $inner $places LNil) True)
(= (classes:every $inner $places (LCons (obligation $ps (prove $_ $lhs $_ $rhs)) $rows))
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
                             (gslt:guard-emitted-frames $program (gslt:declared-frames $target $rules))
                             LNil))
                ($ports (GuardPorts $kind $terms $frames $program)))
           (gslt:guard-inside (GuardSearch $through $mode $target $program $candidate $mapped $ports) $lhs $rhs)))
        ($other none)))))

; Substitute proof arguments at their ordered citations.
(= (gslt:discharge-premise $given $claim)
   (case $claim
     (((hypothesis $index)
       (gslt:get-or (gslt:nth $given (- $index 1)) (gslt:bad "no proof argument at the cited premise" $index)))
      ((scope $sorts $body) (scope $sorts (gslt:discharge-premise $given $body)))
      ((prove $sort $a $op $b $witness) (prove $sort $a $op $b (gslt:discharge-witness $given LNil $witness)))
      ((step $sort $a $b $witness) (step $sort $a $b (gslt:discharge-witness $given LNil $witness)))
      ((member-at $carrier $index) (member-proof $index))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (cons-atom $head (cons-atom (gslt:discharge-premise $given $body) ())))
          (none
           (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
               (if (== (car-atom $claim) each-at)
                   (let* ((($head $fields) (decons-atom $claim)) (($carrier $rest) (decons-atom $fields)))
                     (cons-atom each-proof (gslt:list-to-tuple (gslt:discharge-premises $given LNil (gslt:tuple-list $rest)))))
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
         (scope (cons-atom sorts (cons-atom $sort (cdr-atom $sorts))) (lam $body)))
        ($other (scope (sorts $sort) (lam $inner)))))))

(= (gslt:discharge-use $given $sorts $claim)
   (case $claim
     (((hypothesis $_) (gslt:discharge-premise $given $claim))
      ((matched $choice $body) (matched $choice (gslt:discharge-use $given $sorts $body)))
      ((member-at $_ $index) (member-proof $index))
      ($_ (let $head (if (and (== (get-metatype $claim) Expression) (not (== $claim ()))) (car-atom $claim) none)
            (case $head
              ((each-at
                (cons-atom each-proof (gslt:list-to-tuple (gslt:discharge-premises $given $sorts
                  (gslt:tuple-list (cdr-atom (cdr-atom $claim)))))))
               (each-proof
                (cons-atom each-proof (gslt:list-to-tuple (gslt:discharge-premises $given $sorts
                  (gslt:tuple-list (cdr-atom $claim))))))
               ($_ (let $proof (gslt:discharge-premise $given $claim)
                     (if (gslt:member $head (LCons step (LCons prove (LCons scope (LCons fact LNil)))))
                         (gslt:close-premise $sorts $proof) $proof))))))))))

(= (gslt:discharge-premises $given $sorts LNil) LNil)
(= (gslt:discharge-premises $given $sorts (LCons $node $rest))
   (LCons (gslt:discharge-use $given $sorts $node) (gslt:discharge-premises $given $sorts $rest)))

(= (gslt:discharge-edge $given $sorts $edge)
   (case $edge
     (((symmetry $value $body) (symmetry $value (gslt:discharge-edge $given $sorts $body)))
      ((prove $type $left $op $right $witness)
       (prove $type $left $op $right (gslt:discharge-witness $given $sorts $witness)))
      ((step $type $left $right $witness)
       (step $type $left $right (gslt:discharge-witness $given $sorts $witness)))
      (($action $label $address $value $premises)
       (let $conditions (cons-atom premises (gslt:list-to-tuple
                           (gslt:discharge-premises $given $sorts (gslt:receipt-fields premises $premises))))
         (cons-atom $action ($label $address $value $conditions))))
      ($other (gslt:discharge-premise $given $other)))))

(= (gslt:discharge-edges $given $sorts LNil) LNil)
(= (gslt:discharge-edges $given $sorts (LCons $edge $rest))
   (LCons (gslt:discharge-edge $given $sorts $edge) (gslt:discharge-edges $given $sorts $rest)))

(= (gslt:discharge-witness $given $sorts $witness)
   (cons-atom witness (gslt:list-to-tuple
     (gslt:discharge-edges $given $sorts (gslt:receipt-fields witness $witness)))))

(= (gslt:conditional-use $map $laws $rules (ConditionalImage $label $formals $grades $claim)
     $source $address $ambient $premises $profile)
   (case (gslt:equation-place $source (gslt:context-path $address) $ambient LNil)
     (((EquationPlace $part $depth $frames)
       (case (gslt:map-guard-premises $map $laws $rules LNil $grades (gslt:receipt-fields premises $premises) $profile)
         (((Ok $images) (Ok (RuleApplication (RuleImage $label $formals $claim) $images $depth)))
          ($bad $bad))))
      ($bad $bad))))
