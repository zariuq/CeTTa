; Raw addresses of the guards in declaration order. Repetition means
; two uses of the same proof at this phase, never a new proof search.
(= (schedule:ordered $range $least LNil) True)
(= (schedule:ordered $range $least (LCons $i $more))
   (if (gslt:member $i $range)
       (if (< $i $least) False (schedule:ordered $range $i $more))
       False))

(= (schedule:rule LNil $label $n) none)
(= (schedule:rule (LCons (rewrite $name $ctx $ps $x $y $scope) $more) $label $n)
   (if (== $name $label)
       (some (Site $n (rewrite $name $ctx $ps $x $y $scope)))
       (schedule:rule $more $label (+ $n 1))))

(= (schedule:layout $lang $rules LNil $seen) (Ok $seen))
(= (schedule:layout $lang $rules (LCons $entry $more) $seen)
   (if (and (== (get-metatype $entry) Expression) (not (== $entry ())))
       (let ($label $indices) (decons-atom $entry)
         (case (Pair (schedule:rule $rules $label 0) (gslt:lookup-type $seen $label))
           (((Pair (some (Site $index (rewrite $label $ctx $ps $x $y $scope))) none)
             (let* (($rule (rewrite $label $ctx $ps $x $y $scope))
                    ($slots (gslt:tuple-list $indices))
                    ($arity (gslt:length $ps)))
               (if (and (== (gslt:frame-places $lang $rule) LNil)
                        (schedule:ordered (gslt:range-from 0 $arity) 0 $slots))
                   (schedule:layout $lang $rules $more (LCons ($label (Keep $arity $slots)) $seen))
                   (gslt:invalid "a layout needs ordered premise positions of a contraction" $entry))))
            ($_ (gslt:invalid "a layout names each source rule at most once" $label)))))
       (gslt:invalid "a layout needs a rule followed by its premise positions" $entry)))

(= (schedule:indices $layout $label $arity)
   (case (gslt:lookup-type $layout $label)
     ((none (gslt:range-from 0 $arity))
      ((some (Keep $count $indices))
       (if (== $arity $count) $indices (gslt:bad "the cited arity differs from the layout" $label))))))

(= (schedule:rules $layout LNil) LNil)
(= (schedule:rules $layout (LCons (rewrite $label $ctx $ps $x $y $scope) $more))
   (let $indices (schedule:indices $layout $label (gslt:length $ps))
     (LCons (rewrite $label $ctx (gslt:select-ports $indices $ps) $x $y $scope)
            (schedule:rules $layout $more))))

; Read a checked root computation. The raw body of a standalone computed
; node is checked again. An enclosing inference board requires its own
; transported proof of the earlier nodes.
(= (schedule:root $receipt)
   (case (gslt:computation-root $receipt)
     (((Root $s $x $op $y $proof (Enclosing LNil LNil $_ $_2 LNil))
       (case $proof
         (((prove $s $x $op $y $_3) (Ok $proof))
          ($_4 (Ok (prove $s $x $op $y $proof))))))
      ($_5 (TransportPending schedule-derivation $receipt)))))

(= (schedule:read $side $program $claim $profile)
   (case (gslt:attached $claim)
     (((some $receipt)
       (case (gslt:claim-check $side $program $claim $profile "the attached proof does not replay")
         (((Ok) (case (schedule:root $receipt)
                  (((Ok $body) (schedule:plain $side $program $body $profile)) ($bad $bad))))
          ($bad $bad))))
      (none (schedule:plain $side $program $claim $profile)))))

(= (schedule:plain $side $program $claim $profile)
   (case (gslt:run-stage-goal $program (read-proof $claim) $profile)
     ((((proof-reading $reading) (proof checked (work $_)))
       (case $reading
         (((prove $s $x ~> $y $w) (Ok $reading))
          ((prove $s $x ~>* $y (witness (prove $s $a ~> $b $w)))
           (if (and (gslt:alpha-eq $x $a) (gslt:alpha-eq $y $b))
               (Ok (prove $s $a ~> $b $w))
               (TransportPending schedule-representatives $reading)))
          ($_2 (TransportPending schedule-step $reading)))))
      ($other (gslt:replay-failure $side $claim "the scheduled computation does not replay" $other)))))

; Project only the proof ports, never constructor data. Read-proof
; expands shared bodies and marks each quantified carrier with each-at.
(= (schedule:ports $layout LNil) LNil)
(= (schedule:ports $layout (LCons $first $more))
   (LCons (schedule:project $layout $first) (schedule:ports $layout $more)))

(= (schedule:edge $layout $edge)
   (case $edge
     (((rewrite $label $address $end $premises)
       (let* (($proofs (gslt:receipt-fields premises $premises))
              ($indices (schedule:indices $layout $label (gslt:length $proofs))))
         (case $indices
           (((gslt:bad $why $where) (gslt:bad $why $where))
            (LNil (rewrite $label $address $end))
            ($_ (let $parts (schedule:ports $layout (gslt:select-ports $indices $proofs))
                  (rewrite $label $address $end (gslt:tagged premises $parts))))))))
      ($_2 $edge))))

(= (schedule:project $layout $claim)
   (case $claim
     (((prove $s $x ~> $y (witness $edge)) (prove $s $x ~> $y (witness (schedule:edge $layout $edge))))
      ((step $s $x $y (witness $edge)) (step $s $x $y (witness (schedule:edge $layout $edge))))
      ((scope $sorts $body) (scope $sorts (schedule:project $layout $body)))
      ((member-at $_ $index) (member-proof $index))
      ((matched $choice $body) (matched $choice (schedule:project $layout $body)))
      ($_2 (case (gslt:binder-form $claim)
            (((some (Binder $head $_3 $body)) (gslt:prepend-field $head (gslt:prepend-field (schedule:project $layout $body) ())))
             (none (case (car-atom $claim)
                     ((each-at
                       (let (LCons $_4 $members) (gslt:receipt-fields each-at $claim)
                         (gslt:tagged each-proof (schedule:ports $layout $members))))
                      (premises (gslt:tagged premises (schedule:ports $layout (gslt:receipt-fields premises $claim))))
                      ($_5 $claim))))))))))

; A local firing uses the declarations named by its proof, recursively.
; Inspect only proof constructors. An operation with the same spelling
; as a law in a data field introduces no dependency on that law.
(= (schedule:needed-many $scan LNil $used) $used)
(= (schedule:needed-many $scan (LCons $proof $rest) $used)
   (schedule:needed-many $scan $rest (schedule:needed $scan $proof $used)))

(= (schedule:use $scan $kind $selector $used)
   (if (== $scan queries) $used
       (let $name (case $selector (((occurrence $_ $label) $label) ($label $label)))
         (LCons (if (== $kind rewrite) (Rule $name) (Law $name)) $used))))

(= (schedule:cited $scan $kind $edge $used)
   (case (gslt:receipt-fields $kind $edge)
     (((LCons $selector (LCons $_ (LCons $_2 LNil)))
       (schedule:use $scan $kind $selector $used))
      ((LCons $selector (LCons $_3 (LCons $_4 (LCons $premises LNil))))
       (schedule:needed-many $scan (gslt:receipt-fields premises $premises) (schedule:use $scan $kind $selector $used)))
      ($_5 (LCons all-declarations $used)))))

(= (schedule:needed $scan $proof $used)
   (case $proof
     (((prove $_ $_2 $_3 $_4 $witness) (schedule:needed-many $scan (gslt:receipt-fields witness $witness) $used))
      ((step $_5 $_6 $_7 $witness) (schedule:needed-many $scan (gslt:receipt-fields witness $witness) $used))
      ((scope $_8 $body) (schedule:needed $scan $body $used))
      ((matched $_9 $body) (schedule:needed $scan $body $used))
      ((listed $_10 $body) (schedule:needed $scan $body $used))
      ((symmetry $_11 $edge) (schedule:needed $scan $edge $used))
      ((member-proof $_12) $used)
      ((member-at $_13 $_14) $used)
      ((structural $_15) (if (== $scan queries) $used (LCons all-declarations $used)))
      ((fresh-proof) $used)
      ((fact $_16 $_17 $_18) (if (== $scan queries) (LCons $proof $used) $used))
      ((inhabitant $_19) $used)
      ($_20 (case (gslt:binder-form $proof)
            (((some (Binder $_21 $_22 $body)) (schedule:needed $scan $body $used))
             (none (let $kind (car-atom $proof)
                     (case $kind
                       ((each-proof (schedule:needed-many $scan (gslt:receipt-fields each-proof $proof) $used))
                        (premises (schedule:needed-many $scan (gslt:receipt-fields premises $proof) $used))
                        (presented-fact (schedule:needed-many $scan (gslt:receipt-fields presented-fact $proof) $used))
                        ($_23 (if (or (== $kind rewrite) (or (== $kind forward) (== $kind reverse)))
                                (schedule:cited $scan $kind $proof $used)
                                (LCons all-declarations $used)))))))))))))

(= (schedule:restrict $lang $needed LNil) LNil)
(= (schedule:restrict $lang $needed (LCons $rule $rest))
   (let* (((rewrite $label $_ $_2 $_3 $_4 $_5) $rule)
          ($tail (schedule:restrict $lang $needed $rest)))
     (if (or (gslt:member (Rule $label) $needed) (not (== (gslt:frame-places $lang $rule) LNil)))
         (LCons $rule $tail) $tail)))

; Keep whole declarations, not slices of a family of typed instances.
; Ordinals in evidence refer to the issued source, before restriction.
(= (schedule:laws $needed LNil $i) (Retained LNil LNil))
(= (schedule:laws $needed (LCons $law $more) $i)
   (let* (((equation $label $_ $_2 $_3 $_4 $_5) $law)
          ((Retained $laws $sites) (schedule:laws $needed $more (+ $i 1))))
     (if (gslt:member (Law $label) $needed)
         (Retained (LCons $law $laws) (LCons (equation-site $i $label) $sites))
         (Retained $laws $sites))))

(= (schedule:projected (MapTheory (language $name $types $terms $eqs $rules) $value) $layout $kind $body)
   (let* (($all (schedule:rules $layout $rules))
          ($whole (MapTheory (language $name $types $terms $eqs $all) $value)))
     (if (== $kind phase) (Projection $whole none LNil)
         (let $needed (gslt:dedup (schedule:needed declarations $body LNil))
           (if (gslt:member all-declarations $needed) (Projection $whole none LNil)
               (let* (($lang (language $name $types $terms $eqs $rules))
                      ($active (schedule:rules $layout (schedule:restrict $lang $needed $rules)))
                      ((Retained $laws $sites) (schedule:laws $needed $eqs 0))
                      ($local (MapTheory (language $name $types $terms $laws $active) $value)))
                 (Projection $local (if (== $local $whole) none (some $whole)) $sites)))))))

; A reduced presentation cannot choose a different typed occurrence.
; Check the same projected body first with all declarations available,
; then with the proposed support. Preserve directions and selections.
(= (schedule:graph $program $relations $body $profile)
   (case (gslt:relation-environment $program $relations)
     (((Ok $before)
       (case (gslt:run-stage-goal $before (read-proof $body (citations occurrences selections)) $profile)
         ((((proof-reading $graph) (proof checked (work $_))) (Ok $graph))
          ($other (gslt:replay-failure source $body "the firing does not replay" $other)))))
      ($bad $bad))))

(= (schedule:compare-support none $source $relations $body $profile) (Ok))
(= (schedule:compare-support (some (MapTheory $lang $value)) $source $relations $body $profile)
   (case (gslt:inference-program $lang $value LNil)
     (((Compiled $_ $_2 $program)
       (case (schedule:graph $program $relations $body $profile)
         (((Ok $old)
           (case (schedule:graph $source $relations $body $profile)
             (((Ok $new)
               (if (gslt:alpha-eq $old $new) (Ok)
                   (gslt:invalid "the restricted firing changed its typed citations" ($old $new))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; The boundary interprets terms. It need not map one step to one step.
; All phases have to justify their own rule instances independently.
(= (schedule:boundary (MapReading (MapTheory $source (gvalue $before $_ $_2 $_3 $_4)) $scope)
                      (MapTheory $target $_5) $map $ports)
   (case (gslt:check-operation-images $map $target (gslt:language-terms $source))
     ((ok
       (let $declared (gslt:declaration-bodies (gslt:declarations-of-kind judgment $before))
         (case (gslt:check-judgment-images $map $target $ports $declared)
           ((ok (Ok $map)) ($bad $bad)))))
      ($bad $bad))))

(= (schedule:plan $from $to $written)
   (case (gslt:read-interpretation $from $to $written)
     (((Ok $map $ports) (schedule:boundary $from $to $map $ports))
      ($bad $bad))))

(= (schedule:send (Environment $from $to $sourceRelations $targetRelations $target $profile)
                   $claim (Job $phase $submitted))
   (let* (((MapReading $original $_) $from)
          ((MapTheory $lang $_2) $original)
          ((language $_3 $_4 $_5 $_6 $rules) $lang))
     (case $phase
       ((($kind $written $entries)
         (if (and (or (== $kind phase) (== $kind firing)) (gslt:map-section layout $entries))
           (case (schedule:layout $lang $rules (gslt:receipt-fields layout $entries) LNil)
             (((Ok $layout)
               (case (gslt:read-interpretation $from $to $written)
                 (((Ok $map $ports)
                   (let* (($body (schedule:project $layout $claim))
                          ((Projection $projected $full $sites) (schedule:projected $original $layout $kind $body))
                          ($action (gslt:check-map-interpretation (receipts steps) $map $projected $to $ports $profile)))
                     (case $action
                       (((TheoryMapWitnesses (MapSource $syntax $program $_7 $_8
                              (ComputationImages $laws $_9 $_10 $_11 (RewriteImages steps $images))) $_12 $_13 $_14)
                         (case (schedule:compare-support $full $program $sourceRelations $body $profile)
                           (((Ok)
                             (schedule:receive $submitted $action $body
                               $sourceRelations $targetRelations $target $profile
                               (Transfer $syntax $layout (PhaseRules $laws $images $sites))))
                            ($bad $bad))))
                        ($bad $bad)))))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:invalid "expected phase or firing with an ordered layout" $entries)))
        ($_15 (gslt:invalid "a phase needs an interpretation and layout" $phase))))))

(= (schedule:issue none $action $body $sourceRelations $targetRelations $profile)
   (gslt:transport-theory-path-in $action $body $sourceRelations $targetRelations $profile))
(= (schedule:issue (some $step) (TheoryMapWitnesses (MapSource $_ $source $_2 $_3 $_4) $_5 $_6 $_7)
     $body $sourceRelations $targetRelations $profile)
   (case (gslt:relation-environment $source $sourceRelations)
     (((Ok $program)
       (case (gslt:claim-check source $program $body $profile "the projected proof does not replay")
         (((Ok) (Transported $step)) ($bad $bad))))
      ($bad $bad))))

(= (schedule:receive $submitted $action $body $sourceRelations $targetRelations $target $profile $transfer)
   (case (gslt:bad-in $body)
     ((none (case (schedule:issue $submitted $action $body $sourceRelations $targetRelations $profile)
              (((Transported $proof)
                (case (schedule:read target $target $proof $profile)
                  (((Ok $reading) (Ok (Sent $transfer $reading))) ($bad $bad))))
               ($bad $bad))))
      ((some $bad) $bad))))

(= (schedule:phases $env $claim LNil) (Ok LNil))
(= (schedule:phases $env $claim (LCons $phase $rest))
   (case (schedule:send $env $claim $phase)
     (((Ok $image)
       (case (schedule:phases $env $claim $rest)
         (((Ok $more) (Ok (LCons $image $more))) ($bad $bad))))
      ($bad $bad))))

; Each element has an independent outcome. Skipping a phase at one port
; is allowed. The caller checks that the port as a whole is covered.
(= (schedule:map $f $state LNil) (Ok LNil))
(= (schedule:map $f $state (LCons $x $xs))
   (case ($f $state $x)
     (((Ok $y)
       (case (schedule:map $f $state $xs)
         (((Ok $ys) (Ok (LCons $y $ys))) ($bad $bad))))
      (skip (schedule:map $f $state $xs))
      ($bad $bad))))
(= (schedule:tuple $head $items) (gslt:tagged $head $items))
(= (schedule:number LNil $n) LNil)
(= (schedule:number (LCons (Sent $transfer $claim) $more) $n)
   (LCons (At $n $transfer $claim) (schedule:number $more (+ $n 1))))

(= (schedule:call $term)
   (case $term
     (((prove $s $x ~> $y $w) (schedule:call (step $s $x $y $w)))
      ((step $s $x $y (witness (rewrite $label $at $end $premises)))
       (Ok (Call $s $x $y $label $at (gslt:receipt-fields premises $premises))))
      ((step $s $x $y (witness (rewrite $label $at $end)))
       (Ok (Call $s $x $y $label $at LNil)))
      ($_ (TransportPending schedule-contraction $term)))))

; Native Transform records a context as an address, while a declaration
; records the rule authorizing it. Resolve permissions against the
; actual frame readings, preserving the declaration's original ordinal.
(= (schedule:assumption $lang (rewrite $_ $_2 (LCons (step (fvar $before) (fvar $after)) LNil)
      $lhs $rhs none))
   (case (Pair $lhs $rhs)
     (((Pair (apply $head $xs) (apply $head $ys))
       (let (some ($i $kind)) (gslt:transform-slot $before $after 0
                                  (LCons $before (LCons $after LNil)) none $xs $ys)
         (gslt:context-assumption $lang $head $xs $i $kind)))
      ($_3 collection))))

(= (schedule:frames $lang LNil $i) LNil)
(= (schedule:frames $lang (LCons $rule $more) $i)
   (let* (((rewrite $label $_ $_2 $_3 $_4 $_5) $rule)
          ($places (gslt:frame-places $lang $rule))
          ($rest (schedule:frames $lang $more (+ $i 1))))
     (if (== $places LNil) $rest (LCons (FrameSite $i $label $places (schedule:assumption $lang $rule)) $rest))))

(= (schedule:permissions $kind $head $i LNil) LNil)
(= (schedule:permissions $kind $head $i (LCons (FrameSite $ordinal $label $places $field) $more))
   (let* (($enabled (if (== $kind binder) (gslt:context-body $places $head $i)
                          (gslt:context-port $places $head $i)))
          ($tail (schedule:permissions $kind $head $i $more)))
     (if $enabled (LCons (frame-site $ordinal $label $head $i $field) $tail) $tail)))

; A native address can have several authorized derivations. The word
; lists a site for each context encountered from outside to inside.
; Select only among permissions of this field and this opening.
(= (schedule:pick-frame LNil $index $label) none)
(= (schedule:pick-frame (LCons $site $rest) $index $label)
   (let (frame-site $i $name $_ $_2 $_3) $site
     (if (== ($i $name) ($index $label)) (some $site)
         (schedule:pick-frame $rest $index $label))))

(= (schedule:authorize none $available $head $i)
   (case $available
     (((LCons $site LNil) (Ok $site none))
      ($_ (TransportPending schedule-frame ($head $i $available))))))
(= (schedule:authorize (some LNil) $available $head $i)
   (gslt:invalid "the permission word ends before the address" ($head $i)))
(= (schedule:authorize (some (LCons $choice $more)) $available $head $i)
   (case $choice
     (((site $index $label)
       (case (schedule:pick-frame $available $index $label)
         (((some $site) (Ok $site (some $more)))
          (none (gslt:invalid "the selected frame does not authorize this opening" ($choice $head $i))))))
      ($_ (gslt:invalid "a permission cites an ordinal and its declaration label" $choice)))))

(= (schedule:context-route $frames $term LNil $word)
   (case $word
     (((some (LCons $_ $_2)) (gslt:invalid "the permission word continues past the address" $word))
      ($_3 (Ok LNil)))))
(= (schedule:context-route $frames $term (LCons $i $tail) $word)
   (if (and (== (get-metatype $i) Grounded) (== (get-metatype $term) Expression))
       (let ($head $fields) (decons-atom $term)
         (case (gslt:nth (gslt:tuple-list $fields) $i)
           (((some $x)
             (let* (((Hole $kind $part $rest)
                     (case (Pair (gslt:binder-form $x) $tail)
                       (((Pair (some (Binder $_ $_2 $body)) (LCons 0 $bodyPath)) (Hole binder $body $bodyPath))
                        ($_3 (Hole field $x $tail)))))
                    ($candidates (schedule:permissions $kind $head $i $frames)))
               (case (schedule:authorize $word $candidates $head $i)
                 (((Ok $site $remaining)
                   (case (schedule:context-route $frames $part $rest $remaining)
                     (((Ok $places) (Ok (LCons $site $places))) ($bad $bad))))
                  ($bad $bad)))))
            (none (TransportPending schedule-field ($head $i))))))
       (TransportPending schedule-address $i)))

(= (schedule:position $frames $subject $at $permissions $role)
   (let* (($path (gslt:receipt-fields at $at))
          ($word (case (schedule:join-at $permissions route $role)
                   ((none none) ((some $value) (some (gslt:receipt-fields word $value)))))))
     (case (schedule:context-route $frames $subject $path $word)
       (((Ok $sites) (Ok (place $at (schedule:tuple contexts $sites))))
        ($bad $bad)))))

; Check the given action itself on every child, not only the joins that
; survive at the exterior of a path. Empty conversion is insufficient to
; move to an unselected context or a different rule.
(= (schedule:phase-call (Request $label $arity $receiver $s $x $y $at $profile)
     $map $n $type $a $b $address)
   (case (schedule:ends $map $x $y $profile)
     (((Ok $start $end)
       (if (and (gslt:same $type (gslt:stage-sort $map $s))
                (and (gslt:alpha-eq $start $a) (gslt:alpha-eq $end $b)))
           (let $depth (gslt:free-index-depth $x 0)
             (case (gslt:image-places $map $x $depth (gslt:context-path $at) $profile)
               (((Ok (LCons $path LNil))
                 (if (== $path (gslt:context-path $address))
                     (Ok)
                     (gslt:invalid "the image cites another receiving place" ($label $n $address))))
                ((Ok $other) (TransportPending schedule-places $other))
                ($bad $bad))))
           (gslt:invalid "the receiving call has other operands" ($label $n $start $end))))
      ($bad $bad))))

; Retain the checked declaration position, even when two rules admit
; a step between the same endpoints. The native map has already checked
; the entire declaration and the instance at the supplied address.
(= (schedule:panel $request
     (At $n (Transfer $map $layout $images) $term))
   (let (Request $label $arity (Receiver (Catalog $receiver $frames) $permissions) $_ $_2 $_3 $_4 $_5) $request
     (case (schedule:call $term)
       (((Ok (Call $s $a $b $target $at $ps))
         (case (schedule:phase-call $request $map $n $s $a $b $at)
           (((Ok)
             (case (schedule:position $frames $a $at $permissions $n)
               (((Ok $position)
                 (schedule:panel-site $label $arity $receiver $n (Transfer $map $layout $images)
                   $target $ps $position $s $a $b))
                ($bad $bad))))
            ($bad $bad))))
        ($bad $bad)))))

(= (schedule:panel-site $label $arity $receiver $n (Transfer $map $layout (PhaseRules $laws $images $sites))
      $target $ps $position $s $a $b)
   (case (gslt:find-rule-image $label $images)
     (((some (GuardedImage $label $target $grades (LCons LNil LNil)))
       (case (schedule:rule $receiver $target 0)
         (((some (Site $i (rewrite $_ $_2 $declaration $_3 $_4 $_5)))
           (case (schedule:indices $layout $label $arity)
             (((gslt:bad $why $where) (gslt:invalid $why $where))
              ($slots
               (if (and (== (gslt:length $ps) (gslt:length $slots))
                        (== (gslt:length $ps) (gslt:length $declaration)))
                   (Ok (Panel $n (Transfer $map $layout (PhaseRules $laws $images $sites)) $slots $ps
                         (commit $n $i $target $position (schedule:tuple slots $slots)) $s $a $b))
                   (TransportPending schedule-receiving-arity $target))))))
          (none (gslt:invalid "the receiving site was lost" $target)))))
      ((some (GuardedImage $label $expected $_6 (LCons LNil LNil)))
       (gslt:invalid "a receiving step used another declaration" ($label $expected $target)))
      ($_7 (TransportPending schedule-direct-site ($label $target))))))

(= (schedule:record LNil) LNil)
(= (schedule:record (LCons (Panel $_ $_2 $_3 $_4 $record $_5 $_6 $_7) $more))
   (LCons $record (schedule:record $more)))

; A join belongs to one source call. At this level a proof can be
; supplied before a retained phase, or before the final endpoint.
; Below a rule the address is a premise number. Below a quantifier
; it is a member number. Passing through a scope keeps the address.
(= (schedule:join-list none) LNil)
(= (schedule:join-list (Links $_ $rows $_2)) $rows)

(= (schedule:join-at LNil $key $index) none)
(= (schedule:join-at (LCons $entry $more) $key $index)
   (case $entry
     ((($key $index $value) (some $value))
      ($_ (schedule:join-at $more $key $index)))))

; Every written route, cut and child number has one checked use.
(= (schedule:valid-at $mode LNil $available $arity $seen) (Ok))
(= (schedule:valid-at $mode (LCons $entry $more) $available $arity $seen)
   (case $entry
     ((($kind $i $value)
       (let $permitted (case $kind
              ((before (and (== $mode joins) (gslt:member $i $available)))
               (route (and (== $mode permissions)
                       (and (gslt:member $i $available) (gslt:map-section word $value))))
               (below (and (gslt:member $i (gslt:range-from 0 $arity))
                        (and (gslt:map-section $mode $value) (not (== $value (cons-atom $mode ()))))))
               ($_ False)))
         (if (and $permitted (not (gslt:member ($kind $i) $seen)))
             (schedule:valid-at $mode $more $available $arity (LCons ($kind $i) $seen))
             (if (== $mode joins)
                 (gslt:invalid "a join needs a distinct retained phase or child" $entry)
                 (gslt:invalid "a permission needs a distinct caller, phase or child" $entry)))))
      ($_2 (gslt:invalid "expected an address and evidence" ($mode $entry))))))

(= (schedule:roles LNil) LNil)
(= (schedule:roles (LCons (At $i $_ $_2) $more)) (LCons $i (schedule:roles $more)))

(= (schedule:available LNil) (LCons finish LNil))
(= (schedule:available (LCons (Panel $i $_ $_2 $_3 $_4 $_5 $_6 $_7) $more))
   (LCons $i (schedule:available $more)))

(= (schedule:descend none $i) none)
(= (schedule:descend (Links $target $rows $scope) $i)
   (case (schedule:join-at $rows below $i)
     ((none none)
      ((some $nested) (Links $target (gslt:receipt-fields joins $nested) $scope)))))

(= (schedule:below (Check $boundary $left $right $view $sr $tr $profile $links $permissions) $i)
   (let $child (case (schedule:join-at $permissions below $i)
                 ((none LNil) ((some $nested) (gslt:receipt-fields permissions $nested))))
     (Check $boundary $left $right $view $sr $tr $profile (schedule:descend $links $i) $child)))

(= (schedule:extend none $boundary $sorts) none)
(= (schedule:extend (Links $target $rows $scope) $boundary $sorts)
   (let $more (gslt:receipt-fields sorts (gslt:stage-sort $boundary $sorts))
     (Links $target $rows (gslt:append $scope $more))))

(= (schedule:under (Check $boundary $left $right $view $sr $tr $profile $links $permissions) $sorts)
   (Check $boundary $left $right $view $sr $tr $profile
     (schedule:extend $links $boundary $sorts) $permissions))

(= (schedule:close LNil $claim) $claim)
(= (schedule:close (LCons $s $more) $claim)
   (let $scope (LCons $s $more)
     (scope (schedule:tuple sorts $scope) (gslt:proof-lambdas $claim (gslt:length $scope)))))

(= (schedule:check-link (Links $target $rows $scope) $sort $x $y $proof $profile)
   (case $proof
     (((prove $s $left = $right $_)
       (if (gslt:alpha-eq ($sort $x $y) ($s $left $right))
           (gslt:claim-check target $target (schedule:close $scope $proof) $profile
             "the supplied equality does not replay at this cut")
           (gslt:invalid "the supplied equality has different endpoints" ($sort $x $y $proof))))
      ($_2 (gslt:invalid "a join needs an equality witness" $proof)))))

(= (schedule:bridge $links $profile $i $sort $x $y)
   (case (schedule:join-at (schedule:join-list $links) before $i)
     (((some $proof) (schedule:check-link $links $sort $x $y $proof $profile))
      (none (if (gslt:alpha-eq $x $y) (Ok)
                (if (== $i finish)
                    (gslt:invalid "the last phase misses the mapped finish" ($x $y))
                    (gslt:invalid "a phase starts outside its scheduled boundary" ($i $sort $x $sort $y))))))))

; The start and finish of each recursive call are prescribed by the
; boundary action. A well-formed outer path alone cannot ensure this.
(= (schedule:connect $links $profile $sort $current $end LNil)
   (schedule:bridge $links $profile finish $sort $current $end))
(= (schedule:connect $links $profile $sort $current $end (LCons (Panel $i $_ $_2 $_3 $_4 $s $x $y) $more))
   (if (gslt:same $s $sort)
       (case (schedule:bridge $links $profile $i $sort $current $x)
         (((Ok) (schedule:connect $links $profile $sort $y $end $more)) ($bad $bad)))
       (gslt:invalid "a phase starts outside its scheduled boundary" ($i $sort $current $s $x))))

(= (schedule:connect-node (Check $boundary $_ $_2 $_3 $_4 $_5 $profile $links $_6)
     $arity $s $start $end $panels)
   (case (schedule:valid-at joins (schedule:join-list $links) (schedule:available $panels) $arity LNil)
     (((Ok) (schedule:connect $links $profile (gslt:stage-sort $boundary $s) $start $end $panels))
      ($bad $bad))))

(= (schedule:ends $map $source $target $profile)
   (let $pair (pair (gslt:stage-written-term $map $source) (gslt:stage-written-term $map $target))
     (case (gslt:normalize-equation-term $pair (gslt:free-index-depth $pair 0) $profile)
       (((Ok (pair $x $y)) (Ok $x $y))
        ($bad $bad)))))

; Duplicate ports in a phase cite the same child proof. They count
; separately at their parent, but once in the child's list of phases.
(= (schedule:copies $i LNil LNil $found) $found)
(= (schedule:copies $i (LCons $j $js) (LCons $p $ps) $found)
   (if (== $i $j)
       (case $found
         ((none (schedule:copies $i $js $ps (some $p)))
          ((some $first)
           (if (gslt:alpha-eq $first $p) (schedule:copies $i $js $ps $found)
               (gslt:invalid "copies of one port disagree in a phase" $i)))))
       (schedule:copies $i $js $ps $found)))
(= (schedule:at-slot $i (Panel $n $transfer $slots $ps $_ $_2 $_3 $_4))
   (case (schedule:copies $i $slots $ps none)
     ((none skip) ((some $p) (Ok (At $n $transfer $p))) ($bad $bad))))

(= (schedule:slot (Premises $check $label $proofs $panels) $i)
   (case (schedule:map schedule:at-slot $i $panels)
     (((Ok LNil) (gslt:invalid "no phase carries this premise" ($label $i)))
      ((Ok $uses)
       (let (some $source) (gslt:nth $proofs $i)
         (case (schedule:visit (schedule:below $check $i) $source $uses)
           (((Ok $evidence) (Ok (slot $i $evidence))) ($bad $bad)))))
      ($bad $bad))))

(= (schedule:node $check (Call $s $a $b $label $at $proofs) $images)
   (let* (((Check $boundary (Catalog $rules $frames) $receiver $_ $_2 $_3 $profile $_4 $permissions) $check)
          ($roles (LCons source (schedule:roles $images))))
     (case (schedule:valid-at permissions $permissions $roles (gslt:length $proofs) LNil)
       (((Ok)
         (case (schedule:position $frames $a $at $permissions source)
           (((Ok $position)
             (schedule:node-site $check $rules (Receiver $receiver $permissions) $boundary $profile
               $s $a $b $label $at $proofs $images $position))
            ($bad $bad))))
        ($bad $bad)))))

(= (schedule:node-site $check $rules $receiver $boundary $profile $s $a $b $label $at $proofs $images $position)
   (case (schedule:rule $rules $label 0)
     (((some (Site $index (rewrite $_ $_2 $declared $_3 $_4 $_5)))
       (let $arity (gslt:length $declared)
         (if (== $arity (gslt:length $proofs))
             (schedule:node-ports $check $receiver $boundary $profile $s $a $b $label $at
               $proofs $images $position $index $arity)
             (TransportPending schedule-source-arity $label))))
      (none (gslt:invalid "missing source rule" $label)))))

(= (schedule:node-ports $check $receiver $boundary $profile $s $a $b $label $at
      $proofs $images $position $index $arity)
   (case (schedule:map schedule:panel (Request $label $arity $receiver $s $a $b $at $profile) $images)
     (((Ok $panels)
       (case (schedule:ends $boundary $a $b $profile)
         (((Ok $start $end)
           (case (schedule:connect-node $check $arity $s $start $end $panels)
             (((Ok)
               (let $state (Premises $check $label $proofs $panels)
                 (case (schedule:map schedule:slot $state (gslt:range-from 0 $arity))
                   (((Ok $children)
                     (Ok (event $index $label $position
                           (schedule:tuple commits (schedule:record $panels))
                           (schedule:tuple ports $children))))
                    ($bad $bad)))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; A quantified premise follows the canonical carrier at the actual
; opening. Pull every receiving proof back to its source position.
; Equal bag members have separate keys. A set can share a receiving
; position only if the proof there works for every source use.
(= (schedule:group-order $map $carrier $arity $members $profile)
   (let (Carrier $head $args $binders) (gslt:read-carrier $carrier)
     (if (gslt:stage-unordered-head $map $head)
         (case (gslt:guard-positions $map (Carrier $head $args $binders) $profile)
           (((Ok (Positions $old $new))
             (if (and (== $arity (gslt:length $old))
                      (and (== (gslt:length $members) (gslt:length $new)) (schedule:same-keys $old $new)))
                 (let* (($all (gslt:range-from 0 (gslt:length $new)))
                        ($positions (gslt:citations-in $new $all $old))
                        ($proofs (gslt:select-ports $positions $members)))
                   (Ok (Numbered $proofs (some $positions))))
                 (gslt:invalid "the quantified carrier lost a member" $carrier)))
            ($bad $bad)))
         (if (== $arity (gslt:length $members))
             (Ok (Numbered $members none))
             (gslt:invalid "the ordered group changed its length" $carrier)))))

(= (schedule:group (Group $carrier $arity $profile)
     (At $n (Transfer $map $layout $images) $received))
   (if (gslt:map-section each-at $received)
       (let (LCons $value $members) (gslt:receipt-fields each-at $received)
         (case (schedule:carrier $map $carrier $profile)
           (((Ok $mapped)
             (if (gslt:alpha-eq $mapped $value)
                 (case (schedule:group-order $map $carrier $arity $members $profile)
                   (((Ok $numbered) (Ok (At $n (Transfer $map $layout $images) $numbered)))
                    ($bad $bad)))
                 (gslt:invalid "the quantified carrier changed its ordered members" ($n $value))))
            ($bad $bad))))
       (gslt:invalid "a quantified premise lost its group" $n)))

(= (schedule:group-positions LNil) LNil)
(= (schedule:group-positions (LCons (At $n $_ (Numbered $_2 $positions)) $more))
   (let $tail (schedule:group-positions $more)
     (case $positions
       ((none $tail)
        ((some $indices) (LCons (phase-at $n (schedule:tuple positions $indices)) $tail))))))

(= (schedule:group-record $carrier $items $groups)
   (let $members (schedule:tuple members $items)
     (case (schedule:group-positions $groups)
       ((LNil (group $carrier $members))
        ($routes (group $carrier $members (schedule:tuple ranks $routes)))))))

(= (schedule:at-member $i (At $n $transfer (Numbered $members $_)))
   (let (some $member) (gslt:nth $members $i) (Ok (At $n $transfer $member))))

(= (schedule:member (Members $check $proofs $groups) $i)
   (let (some $source) (gslt:nth $proofs $i)
     (case (schedule:map schedule:at-member $i $groups)
       (((Ok $uses)
         (case (schedule:visit (schedule:below $check $i) $source $uses)
           (((Ok $item) (Ok (at-member $i $item))) ($bad $bad))))
        ($bad $bad)))))

(= (schedule:child-links $check $n)
   (let (Check $_ $_2 $_3 $_4 $_5 $_6 $_7 $links $permissions) $check
     (case (schedule:valid-at joins (schedule:join-list $links) LNil $n LNil)
       (((Ok) (schedule:valid-at permissions $permissions LNil $n LNil))
        ($bad $bad)))))

(= (schedule:each $check (LCons $carrier $proofs) $images $profile)
   (case (schedule:child-links $check (gslt:length $proofs))
     (((Ok) (schedule:each-member $check (LCons $carrier $proofs) $images $profile))
      ($bad $bad))))

; The premises about one member keep their written order.
(= (schedule:listed $count (At $n $transfer $received))
   (let $proofs (if (gslt:map-section premises $received) (gslt:receipt-fields premises $received) LNil)
     (if (== (gslt:length $proofs) $count) (Ok (At $n $transfer (Numbered $proofs none)))
         (gslt:invalid "a member of a quantified premise lost a proof" $n))))
(= (schedule:several $check $proofs $images)
   (let $n (gslt:length $proofs)
     (case (Pair (schedule:child-links $check $n) (schedule:map schedule:listed $n $images))
       (((Pair (Ok) (Ok $groups))
         (case (schedule:map schedule:member (Members $check $proofs $groups) (gslt:range-from 0 $n))
           (((Ok $items) (Ok (schedule:tuple premises $items))) ($bad $bad))))
        ((Pair (Ok) $bad) $bad)
        ((Pair $bad $_) $bad)))))

(= (schedule:each-member $check (LCons $carrier $proofs) $images $profile)
   (let $n (gslt:length $proofs)
     (case (schedule:map schedule:group (Group $carrier $n $profile) $images)
       (((Ok $groups)
         (case (schedule:map schedule:member (Members $check $proofs $groups) (gslt:range-from 0 $n))
           (((Ok $items) (Ok (schedule:group-record $carrier $items $groups))) ($bad $bad))))
        ($bad $bad)))))

(= (schedule:open (Domains $source $expected) (At $n (Transfer $map $layout $images) $claim))
   (case $claim
     (((scope $sorts $body)
       (if (and (== (gslt:stage-sort $map $source) $sorts) (gslt:alpha-eq $expected $sorts))
           (case (gslt:strip-equation-lambdas $body (gslt:length (gslt:receipt-fields sorts $sorts)))
             (((Ok $inner) (Ok (At $n (Transfer $map $layout $images) $inner))) ($bad $bad)))
           (gslt:invalid "the receiving opening has other domains" ($n $sorts))))
      ($_ (gslt:invalid "an image lost the scope of its caller" $n)))))

(= (schedule:scoped $check $sorts $body $images)
   (case (gslt:strip-equation-lambdas $body (gslt:length (gslt:receipt-fields sorts $sorts)))
     (((Ok $source)
       (let (Check $boundary $_ $_2 $_3 $_4 $_5 $_6 $_7 $_8) $check
         (case (schedule:map schedule:open (Domains $sorts (gslt:stage-sort $boundary $sorts)) $images)
           (((Ok $opened)
             (case (schedule:visit (schedule:under $check $sorts) $source $opened)
               (((Ok $child) (Ok (under $sorts $child))) ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

; The native fact records its tuple. At the rows view also retain every
; occurrence of that tuple in this typed provider, in provider order.
(= (schedule:positions $tuple $index LNil) LNil)
(= (schedule:positions $tuple $index (LCons $row $more))
   (let $tail (schedule:positions $tuple (+ 1 $index) $more)
     (if (gslt:alpha-eq $tuple $row) (LCons $index $tail) $tail)))

(= (schedule:lookup $key $sorts $tuple LNil)
   (TransportPending schedule-provider ($key $sorts)))
(= (schedule:lookup $key $sorts $tuple (LCons $table $more))
   (if (gslt:map-section relation-table $table)
       (case (gslt:receipt-fields relation-table $table)
         (((LCons $name (LCons $types $rows))
           (if (gslt:alpha-eq ($key $sorts) ($name $types))
               (case (schedule:positions $tuple 0 $rows)
                 ((LNil (gslt:invalid "the cited tuple has no provider occurrence" ($key $tuple)))
                  ($indices (Ok $indices))))
               (schedule:lookup $key $sorts $tuple $more)))
          ($_ (schedule:lookup $key $sorts $tuple $more))))
       (schedule:lookup $key $sorts $tuple $more)))

(= (schedule:row-record native $indices) membership)
(= (schedule:row-record rows $indices) (schedule:tuple rows $indices))

(= (schedule:rows native $providers $proof) (Ok LNil))
(= (schedule:rows rows $providers (fact $key $sorts $tuple))
   (schedule:lookup $key $sorts $tuple (gslt:receipt-fields relations $providers)))

(= (schedule:fact $proof)
   (case $proof
     (((fact $_ $_2 $_3) (Ok $proof))
      ($_4 (if (gslt:map-section presented-fact $proof)
               (let (LCons $fact $equalities) (gslt:receipt-fields presented-fact $proof) (Ok $fact))
               (TransportPending schedule-guard $proof))))))

; The proof image already checks every move of a conversion. In the
; rows view, also observe each relation premise used by those moves.
; The two ordered records retain repeated reads independently of
; which columns the receiver copies or visits first.
(= (schedule:nested $proof)
   (if (gslt:map-section presented-fact $proof)
       (let (LCons $_ $claims) (gslt:receipt-fields presented-fact $proof)
         (gslt:reverse (schedule:needed-many queries $claims LNil)))
       LNil))

(= (schedule:observed LNil $action $tables $profile $i) (Ok (Observed LNil LNil LNil)))
(= (schedule:observed (LCons $fact $more) $action $tables $profile $i)
   (case $fact
     (((fact $_ $_2 $_3)
       (case (schedule:rows rows $tables $fact)
         (((Ok $positions)
           (let $projected (case $action
                  ((none (Ok $fact))
                   ((some $map) (gslt:map-query-reply $map LNil $fact $profile))))
             (case $projected
               (((Ok $mapped)
                 (case (schedule:observed $more $action $tables $profile (+ $i 1))
                   (((Ok (Observed $keys $counts $reads))
                     (let $key (gslt:alpha-canon LNil $mapped)
                       (Ok (Observed (LCons $key $keys)
                             (LCons ($key (gslt:length $positions)) $counts)
                             (LCons (read-at $i $fact (schedule:tuple rows $positions)) $reads)))))
                    ($bad $bad))))
                ($bad $bad)))))
          ($bad $bad))))
      ($_4 (TransportPending query-dependency $fact)))))

(= (schedule:same-keys $left $right)
   (and (gslt:all-member $left $right) (gslt:all-member $right $left)))

; An occurrence of the same key sees the same provider at each use.
; Compare multiplicity for that key. The proof, not a row lookup,
; determines the order and number of its uses in the target.
(= (schedule:related-reads (QueryReply $n $claim $rows)
     (Observed $left $old $reads) (Observed $right $new $uses))
   (if (schedule:same-keys $left $right)
       (if (schedule:same-keys $old $new)
           (Ok (reply $n $claim $rows
                 (dependencies (schedule:tuple source-reads $reads) (schedule:tuple target-reads $uses))))
           (gslt:invalid "a nested provider changed the number of matching replies" ($n $old $new)))
       (TransportPending query-dependencies ($n $left $right))))

(= (schedule:with-reads native $source $claim $before $after $map $profile $n $rows)
   (Ok (reply $n $claim $rows)))
(= (schedule:with-reads rows $source $claim $before $after $map $profile $n $rows)
   (let* (($left (schedule:nested $source))
          ($right (schedule:nested $claim)))
     (if (== ($left $right) (LNil LNil)) (Ok (reply $n $claim $rows))
         (case (schedule:observed $left (some $map) $before $profile 0)
           (((Ok $old)
             (case (schedule:observed $right none $after $profile 0)
               (((Ok $new) (schedule:related-reads (QueryReply $n $claim $rows) $old $new))
                ($bad $bad))))
            ($bad $bad))))))

(= (schedule:reply (Query $view $source $old $before $tables $profile)
     (At $n (Transfer $map $_ (PhaseRules $laws $rules $_2)) $claim))
   (case (gslt:map-guard-premise $map $laws $rules LNil exact $source $profile)
     (((Ok $wanted)
       (if (gslt:alpha-eq $wanted $claim)
           (case (schedule:fact $claim)
             (((Ok $fact)
               (case (schedule:rows $view $tables $fact)
                 (((Ok $positions)
                   (if (== (gslt:length $old) (gslt:length $positions))
                       (schedule:with-reads $view $source $claim $before $tables $map $profile $n
                         (schedule:row-record $view $positions))
                       (gslt:invalid "the provider changed the number of matching replies"
                         ($n $fact (schedule:row-record $view $old) (schedule:row-record $view $positions)))))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:invalid "a receiving fact or its conversion lost the selected reply" ($n $wanted $claim))))
      ($bad $bad))))

(= (schedule:query $view $before $after $source $images $profile)
   (case (schedule:fact $source)
     (((Ok $fact)
       (case (schedule:rows $view $before $fact)
         (((Ok $old)
           (case (schedule:map schedule:reply (Query $view $source $old $before $after $profile) $images)
             (((Ok $new) (Ok (query-use $source (schedule:row-record $view $old) (schedule:tuple replies $new))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; Native read-proof records the carrier at the actual call site,
; including the domain of every enclosing binder. Compare the entire
; mapped carrier as well as the transported canonical member index.
; Order the individual values while the caller is open. Sorting
; a closed bag of lambdas can give a different order because it
; also counts the caller's binder as part of the stored value.
(= (schedule:carrier $map $source $profile)
   (let (Carrier $head $args $binders) (gslt:read-carrier $source)
     (case (gslt:guard-values $map (Carrier $head $args $binders) $profile)
       (((Ok $values)
         (let* (($kind (gslt:stage-kind $map $head))
                ($sorted (gslt:stage-members $kind (gslt:alpha-canon-list LNil $values)
                           $binders (gslt:length $binders)))
                ($body (gslt:tagged (gslt:stage-sort $map $head) $sorted))
                ($closed (gslt:close-stage-member $binders $body)))
           (case $source
             (((scope $sorts $_) (Ok (scope (gslt:stage-sort $map $sorts) $closed)))
              ($_2 (Ok $closed))))))
        ($bad $bad)))))

(= (schedule:selection (Selection $source $index $profile)
     (At $n (Transfer $map $_ $_2) $claim))
   (case $claim
     (((member-at $carrier $position)
       (case (gslt:map-guard-member $map (gslt:read-carrier $source) $index $profile)
         (((Ok (member-proof $expected))
           (case (schedule:carrier $map $source $profile)
             (((Ok $wanted)
               (if (and (== $position $expected) (gslt:alpha-eq $carrier $wanted))
                   (Ok (reply $n $claim))
                   (gslt:invalid "the selected collection occurrence changed"
                     ($n (member-at $wanted $expected) $claim))))
              ($bad $bad))))
          ($bad $bad))))
      ($_3 (gslt:invalid "a collection premise needs its selected occurrence" ($n $claim))))))

(= (schedule:same $source (At $n $_ $target))
   (if (== $source $target) (Ok $n)
       (gslt:invalid "a receiving guard differs from the source guard" ($n $target))))

(= (schedule:visit $check $claim $images)
   (let (Check $_ $_2 $_3 $view $before $after $profile $links $permissions) $check
     (case $claim
       (((scope $sorts $body) (schedule:scoped $check $sorts $body $images))
        ($_4 (if (and (or (not (== $links none)) (not (== $permissions LNil)))
                    (or (or (== $claim (fresh-proof)) (gslt:map-section member-at $claim))
                        (or (gslt:map-section fact $claim) (gslt:map-section presented-fact $claim))))
                (if (== $permissions LNil)
                    (gslt:invalid "a guard has no child cut" $claim)
                    (gslt:invalid "a guard has no context route" $claim))
                (schedule:non-scope $check $claim $images $view $before $after $profile)))))))

(= (schedule:non-scope $check $claim $images $view $before $after $profile)
   (case $claim
       (((member-at $source $index)
         (case (schedule:map schedule:selection (Selection $source $index $profile) $images)
           (((Ok $replies) (Ok (membership-use $claim (schedule:tuple replies $replies))))
            ($bad $bad))))
        ((fresh-proof)
         (case (schedule:map schedule:same $claim $images)
           (((Ok $ids) (Ok (fresh-at (schedule:tuple phases $ids)))) ($bad $bad))))
        ($other
         (case (car-atom $claim)
           ((each-at (schedule:each $check (gslt:receipt-fields each-at $claim) $images $profile))
            (premises (schedule:several $check (gslt:receipt-fields premises $claim) $images))
            (fact (schedule:query $view $before $after $claim $images $profile))
            (presented-fact (schedule:query $view $before $after $claim $images $profile))
            ($_ (case (schedule:call $claim)
                  (((Ok $call) (schedule:node $check $call $images)) ($bad $bad))))))))))

; Only root joins are additional native path segments. A child join
; relates two separate proof premises and is checked in its own scope.
(= (schedule:insert $rows $key $parts)
   (case (schedule:join-at $rows before $key)
     ((none $parts)
      ((some $proof) (LCons (Equality $proof) $parts)))))

(= (schedule:interleave $rows LNil $i) (schedule:insert $rows finish LNil))
(= (schedule:interleave $rows (LCons $x $xs) $i)
   (schedule:insert $rows $i (LCons (Proper $x) (schedule:interleave $rows $xs (+ $i 1)))))

(= (schedule:steps LNil) LNil)
(= (schedule:steps (LCons (Equality $bridge) $rest))
   (LCons $bridge (schedule:steps $rest)))
(= (schedule:steps (LCons (Proper (At $_ $_2 $step)) $rest))
   (LCons (schedule:project LNil $step) (schedule:steps $rest)))

(= (schedule:equation-sites LNil) LNil)
(= (schedule:equation-sites (LCons (At $n (Transfer $_ $_2 (PhaseRules $_3 $_4 $sites)) $_5) $rest))
   (let $tail (schedule:equation-sites $rest)
     (if (== $sites LNil) $tail
         (LCons (firing-at $n (schedule:tuple equations $sites)) $tail))))
(= (schedule:with-sites $images $origin)
   (case (schedule:equation-sites $images)
     ((LNil $origin)
      ($sites (supported (schedule:tuple firings $sites) $origin)))))

(= (schedule:origins LNil $tree) $tree)
(= (schedule:origins (LCons $row $more) $tree)
   (joined (schedule:tuple joins (LCons $row $more)) $tree))

; A supplied path is a claim to check. Check it on the target first,
; then inspect each supplied step against its source-relative layout.
; No target instance is synthesized in this direction.
(= (schedule:jobs LNil LNil) (Ok LNil))
(= (schedule:jobs LNil (LCons $_ $_2)) (gslt:invalid "a path has more steps than phases" ()))
(= (schedule:jobs (LCons $_ $_2) LNil) (gslt:invalid "a path omits a scheduled step" ()))
(= (schedule:jobs (LCons (Proper $phase) $phases) (LCons $step $steps))
   (case (schedule:jobs $phases $steps)
     (((Ok $rest) (Ok (LCons (Job $phase (some $step)) $rest))) ($bad $bad))))
(= (schedule:jobs (LCons (Equality $bridge) $phases) (LCons $step $steps))
   (if (gslt:alpha-eq $step $bridge)
       (schedule:jobs $phases $steps)
       (gslt:invalid "the submitted path cites another equality" ($bridge $step))))

(= (schedule:produce LNil) LNil)
(= (schedule:produce (LCons $phase $more)) (LCons (Job $phase none) (schedule:produce $more)))

(= (schedule:requested $request $phases $target $profile $rows)
   (case $request
     ((produce (Ok (schedule:produce $phases)))
      ((verify (Scheduled $_ (prove $s $x ~>* $y $witness)))
       (let $claim (prove $s $x ~>* $y $witness)
         (case (gslt:claim-check target $target $claim $profile "the submitted path does not replay")
           (((Ok)
             (if (gslt:map-section witness $witness)
                 (schedule:jobs (schedule:interleave $rows $phases 0) (gslt:receipt-fields witness $witness))
                 (TransportPending schedule-segments $witness)))
            ($bad $bad)))))
      ($_2 (gslt:invalid "expected a schedule record and a receiving path" $request)))))

(= (schedule:verdict produce $origin $path) (Scheduled $origin $path))
(= (schedule:verdict (verify (Scheduled $given (prove $s $a ~>* $b $_))) $origin (prove $sort $x ~>* $y $_2))
   (if (gslt:alpha-eq ($s $a $b) ($sort $x $y))
       (if (gslt:alpha-eq $given $origin)
           (schedule-checked)
           (gslt:invalid "the supplied origins do not follow the schedule" $origin))
       (gslt:invalid "the path does not have the declared exterior" ($x $y))))

; The specializations come from one checked source proof. The final
; native replay uses the original receiver, with its provider tables.
(= (schedule:publish $request $check $source $target $images $profile)
   (case (schedule:visit $check $source $images)
     (((Ok $origin)
       (let* (((Check $boundary $_ $_2 $_3 $_4 $_5 $_6 $links $_7) $check)
              ($rows (schedule:join-list $links))
              ((prove $s $x ~> $y $_8) $source)
              ($steps (schedule:steps (schedule:interleave $rows $images 0))))
         (case (schedule:ends $boundary $x $y $profile)
           (((Ok $start $end)
             (let $path (prove (gslt:stage-sort $boundary $s) $start ~>* $end (schedule:tuple witness $steps))
               (case (gslt:claim-check target $target $path $profile "the phase images do not compose")
                 (((Ok) (schedule:verdict $request (schedule:with-sites $images (schedule:origins $rows $origin)) $path)) ($bad $bad)))))
            ($bad $bad)))))
      ($bad $bad))))

(= (schedule:catalog (language $name $types $terms $eqs $rules))
   (Catalog $rules (schedule:frames (language $name $types $terms $eqs $rules) $rules 0)))

(= (schedule:run $env $before $boundary $view $claim (LCons $initial $rest) $request)
   (if (gslt:map-section permissions $initial)
       (if (== $rest LNil) (gslt:invalid "a schedule needs at least one phase" $initial)
           (schedule:with-joins $env $before $boundary $view $claim $rest $request
             (gslt:receipt-fields permissions $initial)))
       (schedule:with-joins $env $before $boundary $view $claim (LCons $initial $rest) $request LNil)))
