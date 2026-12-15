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

(= (gslt:rigid-formals $rule LNil) LNil)
(= (gslt:rigid-formals $rule (LCons ($name $type) $rest))
   (let* (($scope (gslt:get-or (gslt:premise-dependencies $rule $name) LNil))
          ($sort (gslt:transform-type (gslt:spine-type $scope $type)))
          ($variable (gslt:transform-metavariable $name $rule))
          ($value (form (LCons (token (format-args "(Free {})" ($sort))) (LCons (token (repr $name)) LNil)))))
     (LCons ($variable $value) (gslt:rigid-formals $rule $rest))))

(= (gslt:rigid-form $bindings (token $text))
   (gslt:get-or (gslt:lookup-type $bindings $text) (token $text)))
(= (gslt:rigid-form $bindings (form $children)) (form (gslt:rigid-forms $bindings $children)))
(= (gslt:rigid-forms $bindings LNil) LNil)
(= (gslt:rigid-forms $bindings (LCons $term $rest))
   (LCons (gslt:rigid-form $bindings $term) (gslt:rigid-forms $bindings $rest)))

(= (gslt:guarded-open-rule (Instance $sort $from $to $goals $schema))
   (OpenRule $sort $from $to $goals $schema))
(= (gslt:guarded-open-rule (EquationInstance $type $views $from $to $goals $schema))
   (OpenRule (gslt:transform-type $type) $from $to $goals $schema))

(= (gslt:conditional-formations $target (drewrite $rule))
   (gslt:dedup (gslt:tuple-list (collapse
     (gslt:guarded-open-rule (gslt:rewrite-reading obligation $target $rule))))))
(= (gslt:conditional-formations $target (dequation (equation $label $types $premises $lhs $rhs $binding)))
   (gslt:dedup (gslt:tuple-list (collapse
     (gslt:guarded-open-rule (gslt:equation-instance $target $label $types $premises $lhs $rhs $binding))))))

(= (gslt:check-open-rule $program $direction (OpenRule $sort $lhs $rhs $goals
      (rewrite $label $context $premises $raw-left $raw-right $binding)) $profile)
   (let* (($schema (rewrite $label $context $premises $raw-left $raw-right $binding))
          ($rigid (gslt:rigid-formals $schema $context))
          ($assumptions (parse (gslt:transform-text (form (LCons (token "premises") (gslt:rigid-forms $rigid $goals))))))
          ($left (parse (gslt:transform-text (gslt:rigid-form $rigid $lhs))))
          ($right (parse (gslt:transform-text (gslt:rigid-form $rigid $rhs))))
          ($type (parse $sort))
          ($first (under $assumptions (prove $type $left $direction $right))))
     (case (gslt:run-stage-goal $program $first $profile)
       ((($witness (conditional-proof proved (work $w)))
         (let $claim (prove $type $left $direction $right $witness)
           (case (gslt:run-stage-goal $program (under $assumptions (read-proof $claim)) $profile)
             ((((conditional-proof-reading $checked) (conditional-proof checked (work $work)))
               (some (ConditionalImage $label (gslt:inference-names $context) (gslt:grades $premises) $checked)))
              ($other none)))))
        ($other none)))))

(= (gslt:check-open-rules $program $direction LNil $profile) (some LNil))
(= (gslt:check-open-rules $program $direction (LCons $rule $rest) $profile)
   (case (gslt:check-open-rule $program $direction $rule $profile)
     (((some $image)
       (case (gslt:check-open-rules $program $direction $rest $profile)
         (((some $more) (some (LCons $image $more))) (none none))))
      (none none))))

(= (gslt:derive-conditional-image $mode $target $program ($tag ($kind $label $types $premises $lhs $rhs $binding)) $profile)
   (let* (($conditions (if (== $mode paths) (gslt:as-path-premises $premises) $premises))
          ($direction (if (== $kind equation) = (if (== $mode paths) ~>* ~>)))
          ($forms (gslt:conditional-formations $target ($tag ($kind $label $types $conditions $lhs $rhs $binding)))))
     (if (== $forms LNil) none (gslt:check-open-rules $program $direction $forms $profile))))

; Substitute proof arguments at their ordered citations.
(= (gslt:discharge-premise $given $claim)
   (case $claim
     (((hypothesis $index)
       (gslt:get-or (gslt:nth $given (- $index 1)) (gslt:bad "no proof argument at the cited premise" $index)))
      ((scope $sorts $body) (scope $sorts (gslt:discharge-premise $given $body)))
      ((prove $sort $a $op $b $witness) (prove $sort $a $op $b (gslt:discharge-witness $given $op $witness)))
      ((step $sort $a $b $witness) (step $sort $a $b (gslt:discharge-witness $given ~> $witness)))
      ((member-at $carrier $index) (member-proof $index))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (cons-atom $head (cons-atom (gslt:discharge-premise $given $body) ())))
          (none
           (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
               (if (== (car-atom $claim) each-at)
                   (let* ((($head $fields) (decons-atom $claim)) (($carrier $rest) (decons-atom $fields)))
                     (cons-atom each-proof (gslt:list-to-tuple (gslt:discharge-premises $given (gslt:tuple-list $rest)))))
                   $claim)
               $claim))))))))

(= (gslt:discharge-premises $given LNil) LNil)
(= (gslt:discharge-premises $given (LCons $node $rest))
   (LCons (gslt:discharge-premise $given $node) (gslt:discharge-premises $given $rest)))

(= (gslt:discharge-edge $given $edge)
   (case $edge
     (((symmetry $value $body) (symmetry $value (gslt:discharge-edge $given $body)))
      (($action $label $address $value $premises)
       (let $conditions (cons-atom premises (gslt:list-to-tuple
                           (gslt:discharge-premises $given (gslt:receipt-fields premises $premises))))
         (cons-atom $action ($label $address $value $conditions))))
      ($other $other))))

(= (gslt:discharge-edges $given LNil) LNil)
(= (gslt:discharge-edges $given (LCons $edge $rest))
   (LCons (gslt:discharge-edge $given $edge) (gslt:discharge-edges $given $rest)))

(= (gslt:discharge-witness $given $op $witness)
   (let $nodes (gslt:receipt-fields witness $witness)
     (cons-atom witness (gslt:list-to-tuple
       (if (== $op ~>*) (gslt:discharge-premises $given $nodes) (gslt:discharge-edges $given $nodes))))))

(= (gslt:conditional-use $map $laws $rules (ConditionalImage $label $formals $grades $claim)
     $source $address $ambient $premises $profile)
   (case (gslt:equation-place $source (gslt:receipt-fields at $address) $ambient LNil)
     (((EquationPlace $part $depth $frames)
       (case (gslt:map-guard-premises $map $laws $rules LNil $grades (gslt:receipt-fields premises $premises) $profile)
         (((Ok $images) (Ok (RuleApplication (RuleImage $label $formals $claim) $images $depth)))
          ($bad $bad))))
      ($bad $bad))))
