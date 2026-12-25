; The declaration fixes a tuple order, whereas the receiver can choose
; different inputs from the sender. Construct the complete image tuple
; before projecting its two parts.
(= (gslt:argument-tuple LNil) arguments)
(= (gslt:argument-tuple (LCons $x $xs))
   (gslt:tagged arguments (LCons $x $xs)))
(= (gslt:project-arguments $inputs $outputs $values)
   (if (== (gslt:length $values) (+ (gslt:length $inputs) (gslt:length $outputs)))
       (Pair (gslt:argument-tuple (gslt:select-ports $inputs $values))
             (gslt:argument-tuple (gslt:select-ports $outputs $values)))
       (let $bad (gslt:bad "an argument tuple differs from the declared arity" $values)
         (Pair $bad $bad))))

(= (gslt:stage-ports $map (Positions $old $new) $mode $input $output)
   (case (gslt:nth $old $mode)
     (((some (PortImage $target $names $fields $ins $outs))
       (let* (($all (gslt:append (gslt:receipt-fields arguments $input) (gslt:receipt-fields arguments $output)))
              ($args (gslt:stage-arguments-image $map LNil 0 False $all))
              ($values (gslt:render-image-fields (PortImage $target $names $fields $ins $outs) $args)))
         (gslt:project-arguments $ins $outs $values)))
      ($plain
       (Pair (gslt:stage-judgment-input $map (Positions $old $new) $mode $input)
             (gslt:stage-judgment-output $map (Positions $old $new) $mode $output))))))

(= (gslt:stage-whole $map (Positions $old $new) $mode $arguments)
   (case (gslt:nth $old $mode)
     (((some (PortImage $target $names $fields $ins $outs))
       (let $args (gslt:stage-arguments-image $map LNil 0 False (gslt:receipt-fields arguments $arguments))
         (gslt:argument-tuple (gslt:render-image-fields (PortImage $target $names $fields $ins $outs) $args))))
      ($plain (gslt:stage-written-term $map $arguments)))))

(= (gslt:stage-hypotheses $map $modes $families LNil) LNil)
(= (gslt:stage-hypotheses $map $modes $families (LCons (binding $name $sort) $rest))
   (LCons (binding $name (gslt:stage-sort $map $sort))
          (gslt:stage-hypotheses $map $modes $families $rest)))
(= (gslt:stage-hypotheses $map $modes $families (LCons (hypothesis $family $mode $input $output) $rest))
   (let (Pair $in $out) (gslt:stage-ports $map $modes $mode $input $output)
     (LCons (hypothesis (gslt:stage-judgment-position $families $family) (gslt:stage-judgment-position $modes $mode)
                        $in $out)
            (gslt:stage-hypotheses $map $modes $families $rest))))
(= (gslt:stage-hypotheses $map $modes $families (LCons (hypothesis $family $mode $arguments) $rest))
   (LCons (hypothesis (gslt:stage-judgment-position $families $family) (gslt:stage-judgment-position $modes $mode)
                      (gslt:stage-whole $map $modes $mode $arguments))
          (gslt:stage-hypotheses $map $modes $families $rest)))

(= (gslt:stage-context $map $modes $families $context)
   (let ($head $hypotheses) (decons-atom $context)
     (gslt:tagged context (gslt:stage-hypotheses $map $modes $families (gslt:tuple-list $hypotheses)))))

(= (gslt:stage-sequent $map (sequent $mode $input $output $context))
   (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
          ((Pair $in $out) (gslt:stage-ports $map $modes $mode $input $output)))
     (sequent (gslt:stage-judgment-position $modes $mode) $in $out
       (gslt:stage-context $map $modes $families $context))))
(= (gslt:stage-sequent $map (sequent $mode $arguments $context))
   (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
     (sequent (gslt:stage-judgment-position $modes $mode) (gslt:stage-whole $map $modes $mode $arguments)
       (gslt:stage-context $map $modes $families $context))))

; A rule instance may include a partial substitution. The declaration
; identifies the formal. Only the supplied value is a language term.
(= (gslt:site-arguments $site)
   (if (== (get-metatype $site) Expression)
       (gslt:receipt-fields instance $site)
       (LCons $site LNil)))
(= (gslt:site-index $site)
   (let (LCons $i $args) (gslt:site-arguments $site) $i))
(= (gslt:stage-assignment $map LNil) LNil)
(= (gslt:stage-assignment $map (LCons ($formal $term) $rest))
   (LCons ($formal (gslt:stage-written-term $map $term)) (gslt:stage-assignment $map $rest)))
(= (gslt:stage-inference-site $map $rules $site)
   (let* (((LCons $i $args) (gslt:site-arguments $site))
          ($j (gslt:stage-judgment-position $rules $i)))
     (if (== $args LNil) $j
         (gslt:prepend-field instance (gslt:tagged $j (gslt:stage-assignment $map $args))))))

; A judgment number in a witness is local to that computation. Its
; corresponding parent is a position in the enclosing derivation.
(= (gslt:connect-computation $node LNil) $node)
(= (gslt:connect-computation $node (LCons $parent $rest))
   (case $node
     (((computed $sequent $site $claim)
       (computed $sequent $site $claim (gslt:tagged parents (LCons $parent $rest))))
      ($other $other))))

(= (gslt:stage-computation $map $computations $pos $sequent $site $children)
   (case (gslt:checked-computation $computations $pos)
     (((some ($openings $reading))
       (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
              ((Pair $frames $body) (view:graph $reading))
              ($translated (gslt:stage-proof-reading $map $body))
              ((Pair $image $parents) (gslt:link-reading $translated $children))
              ($claim (view:send $frames (gslt:reading-claim $image))))
         (gslt:connect-computation
           (computed (gslt:stage-sequent $map $sequent) (gslt:stage-judgment-position $rules $site) $claim)
           $parents)))
      (none (gslt:bad "the source computation could not be read" $pos)))))

(= (gslt:stage-derivation-node $map $computations $pos $node)
   (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
     (case $node
       (((inference $sequent $site $fresh $parents $reads $members)
         (if (and (== $reads (reads)) (== $members (members)))
             (inference (gslt:stage-sequent $map $sequent)
               (gslt:stage-inference-site $map $rules $site) $fresh $parents $reads $members)
             (gslt:bad "the theory route needs an image for a selected occurrence" ($reads $members))))
        ((assumption $sequent $slot)
         (assumption (gslt:stage-sequent $map $sequent) $slot))
        ((computed (sequent $mode proof-arguments $output $context) $site $binding)
         (computed (sequent (gslt:stage-judgment-position $modes $mode) proof-arguments
                      (gslt:stage-written-term $map $output) (gslt:stage-context $map $modes $families $context))
           (gslt:stage-judgment-position $rules $site) $binding))
        ((computed $sequent $site $claim $parents)
         (gslt:stage-computation $map $computations $pos $sequent $site
           (gslt:receipt-fields parents $parents)))
        ((computed $sequent $site $claim)
         (gslt:stage-computation $map $computations $pos $sequent $site LNil))
        ($other (gslt:bad "an unrecognized derivation node" $other))))))

(= (gslt:stage-derivation-nodes $map $computations $pos LNil) LNil)
(= (gslt:stage-derivation-nodes $map $computations $pos (LCons $node $rest))
   (LCons (gslt:stage-derivation-node $map $computations $pos $node)
          (gslt:stage-derivation-nodes $map $computations (+ $pos 1) $rest)))

(= (gslt:stage-derivation $map $computations $goal)
   (gslt:tagged derivation (gslt:stage-derivation-nodes $map $computations 1 (gslt:receipt-fields derivation $goal))))

(= (gslt:attached-proof-origins LNil $index) LNil)
(= (gslt:attached-proof-origins (LCons (parameter $name $captures $context $claim $proof) $rest) $index)
   (let (LCons $mode $fields) (gslt:receipt-fields sequent $claim)
     (LCons (protected-body $index $mode) (gslt:attached-proof-origins $rest (+ $index 1)))))

(= (gslt:attached-use-origins LNil) LNil)
(= (gslt:attached-use-origins (LCons $body $rest))
   (LCons (proof-choice $body) (LCons (proof-return $body) (gslt:attached-use-origins $rest))))

(= (gslt:extend-proof-positions (Positions $old $new) $origins)
   (Positions (gslt:append $old $origins) (gslt:append $new $origins)))

(= (gslt:stage-attached-bodies $map $readings $index LNil) LNil)
(= (gslt:stage-attached-bodies $map $readings $index (LCons $body $rest))
   (case $body
     (((parameter $name $captures $context $claim $proof)
       (case (gslt:definition-reading $readings $index)
         (((some ($steps $premises $computations))
           (let (Indexed $modes $families $rules) (gslt:interp-judgments $map)
             (LCons (parameter $name $captures
                      (gslt:stage-context $map $modes $families $context)
                      (gslt:stage-sequent $map $claim)
                      (gslt:stage-derivation $map (gslt:receipt-fields computations $computations) $proof))
                    (gslt:stage-attached-bodies $map $readings (+ $index 1) $rest))))
          (none (LCons (gslt:bad "the attached proof could not be read" $name) LNil)))))
      ($other (LCons (gslt:bad "an attached proof needs a parameter declaration" $other) LNil)))))

(= (gslt:stage-receipt $map $computations $readings $goal)
   (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
          ((ReceiptParts $definitions $root) (gslt:receipt-parts $goal))
          ($bodies (gslt:attached-proof-origins $definitions 0))
          ($sites (gslt:append $bodies (gslt:attached-use-origins $bodies)))
          ($extended (gslt:interp-with-judgments $map
                       (Indexed (gslt:extend-proof-positions $modes $bodies)
                                (gslt:extend-proof-positions $families $bodies)
                                (gslt:extend-proof-positions $rules $sites))))
          ($transported (gslt:stage-attached-bodies $extended $readings 0 $definitions))
          ($proof (gslt:stage-derivation $extended $computations $root)))
     (gslt:receipt-with-bodies $transported $proof)))

(= (gslt:checked-derivation-image $map $computations $readings $target $goal $profile)
   (let $image (gslt:stage-receipt $map $computations $readings $goal)
     (case (gslt:bad-in $image)
       (((some (gslt:bad choice-order $choice)) (TransportPending choice-order $choice))
        ((some (gslt:bad $reason $detail)) (gslt:refused $reason $detail))
        (none
         (case (gslt:receipt-result (gslt:tuple-list (gslt:run-stage-goal $target (read-judgment $image) $profile)))
           ((((judgment-proof checked $claim)) (Transported $image))
            (((judgment-proof incomplete)) (TransportPending target $image))
            (((judgment-proof undecided)) (TransportPending target $image))
            ($other (gslt:derivation-failure "the target does not replay the transported derivation" $other)))))))))

(= (gslt:transport-derivation $map $source $target $goal $profile)
   (case (gslt:read-derivation-receipt $map $source $goal $profile)
     ((((judgment-proof checked $claim) $instances $frames $computations $definitions)
       (gslt:checked-derivation-image (gslt:for-replay $map $target) (gslt:receipt-fields computations $computations)
         (gslt:receipt-fields definitions $definitions) $target $goal $profile))
      (((judgment-proof incomplete)) (TransportPending source $goal))
      (((judgment-proof undecided)) (TransportPending source $goal))
      ($other (gslt:derivation-failure "the source derivation does not replay" $other)))))

(= (gslt:transport-transform-proof (CompiledRoute $map $source $target) $written $profile)
   (let $goal (gslt:given-data $written)
     (if (or (== (car-atom $goal) derivation) (== (car-atom $goal) with-lemmas))
         (gslt:transport-derivation $map $source $target $goal $profile)
         (gslt:transport-computation $map $source $target $goal $profile))))
