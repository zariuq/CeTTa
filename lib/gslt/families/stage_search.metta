(= (gslt:stage-specification $stage)
   (case $stage
     (((stage $file $name) (Ok $file $name relations))
      ((stage $file $name $relations) (Ok $file $name $relations))
      ((stage-at $index $presentation) (gslt:stage-specification $presentation))
      ((receipts $presentation) (gslt:stage-specification $presentation))
      ($other (gslt:invalid "expected a stage with a file and theory" $other)))))

(= (gslt:compile-probe-stage $stage $library)
   (case (gslt:stage-reading $stage $library)
     (((Ok $program $_) (Ok $program)) ($bad $bad))))

(= (gslt:compile-inference-stage $stage $library)
   (case (gslt:stage-reading-in indexed $stage $library)
     (((Ok $program $_) (Ok $program)) ($bad $bad))))

; A receiver of citations needs the original declaration positions,
; including those inside a provider. Preserve that reading on each hop.
(= (gslt:stage-source indexed $lang $named) (gslt:inference-program $lang $named LNil))
(= (gslt:stage-source tree $lang $named) (gslt:compile-declarations $lang $named LNil))
(= (gslt:stage-program indexed $source $lang $named) $source)
(= (gslt:stage-program tree $source $lang $named) (StageActions $source $lang $named ""))

(= (gslt:stage-reading $stage $library)
   (gslt:stage-reading-in tree $stage $library))
; A literal carrier can have infinitely many values. Its declaration
; contains the recognizer for a supplied value and the enumeration
; that reports an open frontier for an unbounded sort.
(= (gslt:stage-reader points (gvalue $items $_ $_1 $_2 $_3))
   (if (== (gslt:literal-carriers $items) LNil) tree indexed))
(= (gslt:stage-reader tree $_) tree)
(= (gslt:stage-reader indexed $_) indexed)
; (receipts (stage ...)) asks for the declared inferences, as in
; --inferences. Keep the choice in the name of the stage so that a
; probe cannot silently join two different readings of the same page.
(= (gslt:stage-projection $stage $reader)
   (case $stage
     (((receipts $_) indexed)
      ((stage-at $_1 $inner) (gslt:stage-projection $inner $reader))
      ($_2 $reader))))
(= (gslt:stage-reading-in $reader $stage $library)
   (case (gslt:stage-specification $stage)
     (((Ok $file $name $relations)
       (case (gslt:map-reading $file $name $library)
         (((MapReading (MapTheory $lang $named) $scope)
           (let $format (gslt:stage-reader (gslt:stage-projection $stage $reader) $named)
             (case (gslt:stage-source $format $lang $named)
               (((Compiled $rules $frames $source)
                 (case (gslt:relation-environment (gslt:stage-program $format $source $lang $named) $relations)
                   (((Ok $linked) (Ok (StageProgram $stage (Presented $source $lang $named) $linked) $scope))
                    ((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
                    ($problem $problem))))
                ($bad $bad)))))
          ($bad $bad))))
      ($bad $bad))))

; Form the point in its own stage and keep the representative used by native replay.
; The native Transform reader permits unknown heads in an open
; program. A point of a specified language has a fixed signature.
; Only a missing declaration can turn unfinished formation into a
; definite refusal. Bare names and free objects retain their scopes.
(= (gslt:missing-head $terms $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($head $args) (decons-atom $term)
         (if (== (get-type $head) String)
             (case (gslt:rule-of $head $terms)
               ((none (some $head))
                ((some $_) (gslt:missing-child $terms (gslt:tuple-list $args)))))
             (case (gslt:binder-form $term)
               (((some (Binder $_2 $_3 $body)) (gslt:missing-head $terms $body))
                (none
                 (case $head
                   ((@apply (gslt:missing-child $terms (gslt:tuple-list $args)))
                    ((HashBag $_4) (gslt:missing-child $terms (gslt:tuple-list $args)))
                    ((HashSet $_5) (gslt:missing-child $terms (gslt:tuple-list $args)))
                    ((Vec $_6) (gslt:missing-child $terms (gslt:tuple-list $args)))
                    ($_7 none))))))))
       none))
(= (gslt:missing-child $terms LNil) none)
(= (gslt:missing-child $terms (LCons $x $rest))
   (case (gslt:missing-head $terms $x)
     ((none (gslt:missing-child $terms $rest)) ($missing $missing))))

(= (gslt:form-probe-point (StageProgram $stage $source $program) $sort $value $profile)
   (case (gslt:run-stage-goal $program (canonical $sort $value) $profile)
     ((((canonical-value $formed) (canonical checked (work $w)))
       (Ok (StagePoint (StageProgram $stage $source $program) (Object $sort) $formed)))
      (((canonical unfinished (work $w)))
       (let (Presented $_ $lang $_2) $source
         (case (gslt:missing-head (gslt:language-terms $lang) $value)
           (((some $head) (gslt:invalid "the stage has no such constructor" ($stage $head)))
            (none (TransportPending stage-point ($stage $sort)))))))
      (((canonical invalid (work $w)))
       (gslt:invalid "the endpoint is not formed at its stage" (at $stage $sort $value)))
      (((canonical refused (work $w)))
       (gslt:invalid "the endpoint is not formed at its stage" (at $stage $sort $value)))
      ($other $other))))

(= (gslt:probe-point $endpoint $library $profile)
   (gslt:probe-point-in tree $endpoint $library $profile))
(= (gslt:probe-point-in $format $endpoint $library $profile)
   (case (gslt:point-reading-in $format $endpoint $library $profile)
     (((Ok $point $_) (Ok $point)) ($bad $bad))))

(= (gslt:point-reading $endpoint $library $profile)
   (gslt:point-reading-in tree $endpoint $library $profile))
(= (gslt:point-reading-in $format $endpoint $library $profile)
   (case $endpoint
     (((at $stage $sort $term)
       (case (gslt:stage-reading-in $format $stage $library)
         (((Ok $program $scope)
           (case (gslt:form-probe-point $program $sort $term $profile)
             (((Ok $point) (Ok $point $scope)) ($bad $bad))))
          ($bad $bad))))
      ($other (gslt:invalid "expected an endpoint at a named stage" $other)))))

; A provider observes a single step at its input sort. Other sorts
; can use paths when no strict consumer depends on them.
(= (gslt:probe-strength LNil) paths)
(= (gslt:probe-strength (LCons $decl $rest))
   (let $strength (gslt:probe-strength $rest)
     (case $decl
       (((relation-step $_ $_2 $from $_3)
         (case (decons-atom $from)
           (((from $args) (let $sort (car-atom $args) (grade:require (repr $sort) $strength)))
            ($_4 steps))))
        ($_5 $strength)))))

(= (gslt:provider-end $map $end)
   (let* ((($side $args) (decons-atom $end))
          (($sort $positions) (decons-atom $args))
          (($head $fields) (decons-atom $positions))
          ($result (if (== (get-type $head) Number) $positions
                       (gslt:stage-application $map $head (gslt:tuple-list $fields)))))
     (gslt:prepend-field $side (gslt:prepend-field (gslt:stage-sort $map $sort) $result))))

(= (gslt:provider-tuples $map LNil) LNil)
(= (gslt:provider-tuples $map (LCons $tuple $rest))
   (let $terms (gslt:stage-term-arguments $map LNil 0 (gslt:receipt-fields tuple $tuple))
     (LCons (gslt:tagged tuple $terms) (gslt:provider-tuples $map $rest))))

; Interpret every row by the checked argument action used for a
; premise citation. A table with no rows still supplies a signature.
(= (gslt:provider-facts $map $name $sorts LNil) LNil)
(= (gslt:provider-facts $map $name $sorts (LCons $tuple $more))
   (LCons (gslt:query-reply $map $name $sorts $tuple LNil)
          (gslt:provider-facts $map $name $sorts $more)))

(= (gslt:provider-table $map $name $sorts $values)
   (case (gslt:judgment-image $map $name)
     (((PortImage $_ $_2 $_3 $_4 $_5)
       (case (gslt:lookup-type (gslt:interp-collections $map) (QueryTypes $name))
         (((some (Telescopes $source $receiving))
           (ProjectedTable $map $name $sorts $source $receiving $values))
          ($_6 (TransportPending provider-telescope $name)))))
      ($target
       (gslt:prepend-field relation-table
         (gslt:prepend-field $target (gslt:tagged (gslt:stage-sort $map $sorts)
                              (gslt:provider-tuples $map $values))))))))

(= (gslt:provider-image $map $provider)
   (case $provider
     (((collection-members $name $sorts)
       (case (gslt:judgment-image $map $name)
         (((PortImage $_ $_2 $_3 $_4 $_5) (ProjectedMembers $map $name $sorts))
          ($target (collection-members $target (gslt:stage-sort $map $sorts))))))
      ((relation-step $name $sorts $from $to)
       (case (gslt:judgment-image $map $name)
         (((PortImage $_6 $_7 $_8 $_9 $_10) (ProjectedTransition $map $name $sorts $from $to))
          ($target (relation-step $target (gslt:stage-sort $map $sorts)
                     (gslt:provider-end $map $from) (gslt:provider-end $map $to))))))
      ($table
       (let (LCons $name (LCons $sorts $values)) (gslt:receipt-fields relation-table $table)
         (gslt:provider-table $map $name $sorts $values))))))

(= (gslt:provider-images $map LNil) LNil)
(= (gslt:provider-images $map (LCons $head $tail))
   (LCons (gslt:provider-image $map $head) (gslt:provider-images $map $tail)))

; Inclusion preserves the existence of proofs. No assumption about
; uniqueness or the number of occurrences of a tuple is made here.
(= (gslt:contains-tuples LNil $available) True)
(= (gslt:contains-tuples (LCons $tuple $rest) $available)
   (and (gslt:member $tuple $available) (gslt:contains-tuples $rest $available)))

(= (gslt:includes-provider $image $written)
   (let* ((($kind $need) (decons-atom $image))
          (($actual $have) (decons-atom $written)))
     (if (and (== $kind relation-table) (== $actual relation-table))
         (let* (((LCons $name (LCons $sorts $tuples)) (gslt:tuple-list $need))
                ((LCons $other (LCons $types $values)) (gslt:tuple-list $have)))
           (and (gslt:alpha-eq ($name $sorts) ($other $types))
                (gslt:contains-tuples (gslt:alpha-canon-list LNil $tuples)
                                      (gslt:alpha-canon-list LNil $values))))
         (gslt:alpha-eq $image $written))))

(= (gslt:provides $image LNil) False)
(= (gslt:provides $image (LCons $head $rest))
   (if (gslt:includes-provider $image $head) True (gslt:provides $image $rest)))

; A relation declaration is indexed by both its name and its sort
; vector. Split a nonempty image at these keys. Retain the order and
; multiplicity of the rows at each key, including repeated replies.
(= (gslt:partition-facts $key LNil) (Rows LNil LNil))
(= (gslt:partition-facts $key (LCons (fact $head $types $tuple) $more))
   (let (Rows $same $other) (gslt:partition-facts $key $more)
     (if (gslt:alpha-eq $key ($head $types))
         (Rows (LCons $tuple $same) $other)
         (Rows $same (LCons (fact $head $types $tuple) $other)))))

(= (gslt:provider-tables LNil) LNil)
(= (gslt:provider-tables (LCons (fact $head $sorts $tuple) $more))
   (let* (((Rows $same $other) (gslt:partition-facts ($head $sorts) $more))
          ($rows (gslt:list-to-tuple (LCons $tuple $same)))
          ($table (gslt:prepend-field relation-table (gslt:prepend-field $head (cons-atom $sorts $rows)))))
     (LCons $table (gslt:provider-tables $other))))

; A missing target index cannot be inferred by sampling an empty table.
(= (gslt:empty-table $map $name $sorts $source $target $profile)
   (case (provider:header $map $name $sorts $source $target $profile)
     (((Ok (Header $image $types $_))
       (if (== (gslt:free-index-depth $types 0) 0)
           (Ok (LCons (relation-table (gslt:judgment-target $image) $types) LNil))
           (TransportPending empty-provider-telescope $name)))
      ($bad $bad))))

; Native tables admit replies at a fixed signature. A port projection
; derives its target signature from the fields, so it additionally
; needs the source telescope to specialize to that signature. A reply
; requiring an index conversion can still support an individual firing.
; The conversion must not be inferred by a whole-stage image.
(= (gslt:check-provider-rows $name $types $source LNil $index $profile) (Ok))
(= (gslt:check-provider-rows $name $types $source (LCons $row $more) $index $profile)
   (let $fields (gslt:receipt-fields tuple $row)
     (if (== (gslt:length $fields) (gslt:length (gslt:port-types $source)))
         (case (gslt:table-shape $source $fields $profile)
           (((Ok $declared)
             (if (gslt:alpha-eq $types $declared)
                 (gslt:check-provider-rows $name $types $source $more (+ $index 1) $profile)
                 (TransportPending source-provider-telescope ($name $index $types $declared))))
            ($bad $bad)))
         (TransportPending source-provider-arity ($name $index $types)))))

(= (gslt:project-tables $map $name $sorts $source $target LNil $profile)
   (gslt:empty-table $map $name $sorts $source $target $profile))
(= (gslt:project-tables $map $name $sorts $source $target (LCons $row $more) $profile)
   (let $entries (LCons $row $more)
     (case (gslt:check-provider-rows $name $sorts $source $entries 0 $profile)
       (((Ok)
         (case (classes:applications (gslt:provider-facts $map $name $sorts $entries) $profile)
           (((Ok $rows) (Ok (gslt:provider-tables $rows))) ($bad $bad))))
        ($bad $bad)))))

(= (gslt:provider-declarations $image $profile)
   (gslt:provider-declarations-at $image none $profile))
(= (gslt:provider-declarations-at $image $receiver $profile)
   (case $image
     (((ProjectedMembers $map $name $sorts) (provider:members $map $name $sorts $profile))
      ((ProjectedTransition $map $name $sorts $from $to)
       (provider:transition $map $name $sorts $from $to $receiver $profile))
      ((ProjectedTable $map $name $sorts $source $target $values)
       (gslt:project-tables $map $name $sorts $source $target $values $profile))
      ((TransportPending $_ $_2) $image)
      ($_3 (case (gslt:normalize-equation-term $image 0 $profile)
            (((Ok $value) (Ok (LCons $value LNil))) ($bad $bad)))))))

(= (gslt:check-declarations LNil $available) (Ok))
(= (gslt:check-declarations (LCons $value $more) $available)
   (if (gslt:provides $value $available) (gslt:check-declarations $more $available)
       (gslt:invalid "the receiving stage drops a relation declaration or fact" $value)))

(= (gslt:check-providers LNil $available $profile) (Ok))
(= (gslt:check-providers (LCons $image $rest) $available $profile)
   (case (gslt:bad-in $image)
     (((some $bad) $bad)
      (none
       (case (gslt:provider-declarations-at $image (some $available) $profile)
         (((Ok $tables)
           (case (gslt:check-declarations $tables $available)
             (((Ok) (gslt:check-providers $rest $available $profile)) ($bad $bad))))
          ($bad $bad)))))))

; An index can contain a derived operation. At a typed boundary reduce
; the applications introduced by its image, with the same scope and
; work allowance as for a value. A saturated sort name needs no work.
(= (gslt:sort-image $map $sort $profile)
   (let $image (gslt:stage-sort $map $sort)
     (case (gslt:bad-in $image)
       ((none (if (== (get-metatype $image) Expression)
                  (gslt:normalize-equation-term $image 0 $profile) (Ok $image)))
        ((some $bad) $bad)))))

(= (gslt:carry-probe-point $map $sort $term $program $profile)
   (let $image (gslt:stage-image $map $term LNil 0 False)
     (case (gslt:bad-in $image)
       ((none
         (case (gslt:normalize-equation-term $image 0 $profile)
           (((Ok $value)
             (case (gslt:sort-image $map $sort $profile)
               (((Ok $type) (gslt:form-probe-point $program $type $value $profile))
                ($bad $bad))))
            ($bad $bad))))
        ((some $bad) $bad)))))

; A route can act on a term, a proof or both. Retain the checked
; interpretation with the signature map so both uses share one reading.
(= (gslt:probe-action ($file $from) $to (extend $name) $library $profile $strength)
   (case $strength
     (((receipts $_) (gslt:compile-inference-route $file $from $name $library))
      ($other (gslt:compile-transform-route $file $from $name $library)))))
(= (gslt:probe-action $from $to (interpret $s $o $j) $library $profile $strength)
   (gslt:check-transform-map-in $strength $from $to $library (interpret $s $o $j) $profile))
(= (gslt:probe-action $from $to (interpret $s $o $j $r) $library $profile $strength)
   (gslt:check-transform-map-in $strength $from $to $library (interpret $s $o $j $r) $profile))

(= (gslt:probe-map $action)
   (case $action
     (((CompiledRoute $map $before $after) (Ok $map (gslt:action-code $before) (gslt:action-code $after) $action))
      ((TheoryMapWitnesses (MapSource $map $before $_ $_2 $_3) $after $_4 $_5)
       (case (gslt:bad-in (gslt:interp-ops $map))
         ((none (Ok $map (gslt:action-code $before) (gslt:action-code $after) $action))
          ((some $bad) $bad))))
      ($bad $bad))))

(= (gslt:probe-image $map (Object $sort) $term $program $profile)
   (gslt:carry-probe-point $map $sort $term $program $profile))

; A query transports one term. An invariant checks all constructors
; in its support. Both need the same map and provider evidence.
(= (gslt:probe-arrow (StagePoint $program $kind $term) $dest $written $library $profile)
   (case (gslt:checked-arrow $program $dest $written $library $profile)
     (((Ok $map $target)
       (gslt:probe-image $map $kind $term $target $profile))
      ($bad $bad))))

; An arrow of a family carries every proof of its source.
(= (gslt:checked-arrow (StageProgram $stage (Presented $source $lang (gvalue $items $e $o $b $d)) $program)
                       $dest $written $library $profile)
   (case (gslt:checked-probe-action
           (StageProgram $stage (Presented $source $lang (gvalue $items $e $o $b $d)) $program)
           $dest $written $library $profile)
     (((Ok $map (StageProgram $name (Presented $target $new $value) $text) $_)
       (case (gslt:check-values-kept $map $lang $items $new)
         (((Ok) (Ok $map (StageProgram $name (Presented $target $new $value) $text)))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:checked-probe-action $source $dest $written $library $profile)
   (gslt:checked-probe-action-in paths $source $dest $written $library $profile))

; A map can itself supply a derivation with numbered premises. Verify
; those positions in the declared source and target of this arrow.
(= (gslt:indexed-images LNil) False)
(= (gslt:indexed-images (LCons $row $rest))
   (case $row
     ((($_ (by $_1 $proof)) (if (gslt:map-section derivation $proof) True (gslt:indexed-images $rest)))
      ($other (gslt:indexed-images $rest)))))
(= (gslt:indexed-arrow $written)
   (case $written
     (((interpret $_ $_1 $_2 $rules)
       (if (gslt:map-section rewrites $rules) (gslt:indexed-images (gslt:receipt-fields rewrites $rules)) False))
      ($other False))))
(= (gslt:checked-probe-action-in $mode (StageProgram $stage (Presented $source $lang $named) $program)
                                $dest $written $library $profile)
   (let $indexed (== (get-type $program) String)
     (if (and (not $indexed) (gslt:indexed-arrow $written))
         (case (gslt:compile-inference-stage $stage $library)
           (((Ok (StageProgram $_ (Presented $before $_1 $_2) $_3))
             (gslt:checked-stage-action $mode $stage $before True $dest $written $library $profile))
            ($bad $bad)))
         (gslt:checked-stage-action $mode $stage $source $indexed $dest $written $library $profile))))
; A query about one step strengthens every sort. A provider names
; just the relation its evidence uses.
(= (gslt:checked-stage-action $mode $stage $source $indexed $dest $written $library $profile)
   (case (Pair (gslt:stage-specification $stage) (gslt:stage-specification $dest))
     (((Pair (Ok $file $from $relations) (Ok $target-file $to $target-relations))
       (case (gslt:probe-map
               (gslt:probe-action ($file $from) ($target-file $to) $written $library $profile
                 (let $strength (if (== $mode steps) steps (gslt:probe-strength (gslt:receipt-fields relations $relations)))
                   (if $indexed (receipts $strength) $strength))))
         (((Ok $map $before $after $action)
           (case (if $indexed (gslt:compile-inference-stage $dest $library) (gslt:compile-probe-stage $dest $library))
             (((Ok (StageProgram $name (Presented $target $new-lang $new-named) $text))
               (if (and (gslt:same $source $before) (gslt:same $target $after))
                   (case (gslt:check-providers (gslt:provider-images $map (gslt:receipt-fields relations $relations))
                             (gslt:receipt-fields relations $target-relations) $profile)
                     (((Ok) (Ok $map
                               (StageProgram $name (Presented $target $new-lang $new-named) $text)
                               (Action $action $relations $target-relations)))
                      ($bad $bad)))
                   (gslt:invalid "the compiled map has different stage presentations" ($stage $dest))))
              ($bad $bad))))
          ($bad $bad))))
      ((Pair (gslt:invalid $why $info) $other) (gslt:invalid $why $info))
      ((Pair $first $bad) $bad))))

(= (gslt:applied-stage $file $theory $extension $relations)
   (let* (((Selected $entry $notation) (gslt:selection $theory))
          ($value (gslt:prepend-field $extension ($entry)))
          ($result (if (== $notation ()) $value (using $value $notation))))
     (if (== $relations relations) (stage $file $result)
         (stage $file $result $relations))))

; A growth hop can derive its destination by applying its theory to the
; preceding selector. The route and the stage use that same application.
(= (gslt:inherit-providers $file $theory $extension $env $library)
   (if (== $env relations)
       (Ok (gslt:applied-stage $file $theory $extension relations) (extend $extension))
       (case (gslt:compile-transform-route $file $theory $extension $library)
         (((CompiledRoute $map $source $target)
           (let $images (gslt:provider-images $map (gslt:receipt-fields relations $env))
             (case (gslt:bad-in $images)
               ((none (Ok (gslt:applied-stage $file $theory $extension
                             (gslt:tagged relations $images)) (extend $extension)))
                ((some $bad) $bad)))))
          ($bad $bad)))))

; Two diagram objects may present identical rules. Keep the index in
; the endpoints and in the routes. Only source elaboration forgets it.
(= (gslt:growth-target $stage $result)
   (case (Pair $stage $result)
     (((Pair (stage-at $index $base) (Ok $next $map)) (Ok (stage-at $index $next) $map))
      ($other $result))))

(= (gslt:route-arrow $stage $hop $library)
   (case $hop
     (((to $dest (extend $extension)) (Ok $dest (extend $extension)))
      ((to $dest (interpret $s $ops $j)) (Ok $dest (interpret $s $ops $j)))
      ((to $dest (interpret $s $ops $j $r)) (Ok $dest (interpret $s $ops $j $r)))
      ((grow $extension)
       (case (gslt:stage-specification $stage)
         (((Ok $file $theory $relations)
           (gslt:growth-target $stage (gslt:inherit-providers $file $theory $extension $relations $library)))
          ($bad $bad))))
      ((grow $extension $supplied)
       (case (gslt:stage-specification $stage)
         (((Ok $file $theory $relations)
           (gslt:growth-target $stage (Ok (gslt:applied-stage $file $theory $extension $supplied) (extend $extension))))
          ($bad $bad))))
      ($bad (gslt:invalid "a route hop needs a stage map or a theory extension" $bad)))))

(= (gslt:follow-probe-route $point LNil $library $profile) (Ok $point))
(= (gslt:follow-probe-route (StagePoint (StageProgram $stage $raw $program) $sort $term)
                           (LCons $hop $rest) $library $profile)
   (case (gslt:route-arrow $stage $hop $library)
     (((Ok $dest $map)
       (case (gslt:probe-arrow (StagePoint (StageProgram $stage $raw $program) $sort $term)
                              $dest $map $library $profile)
         (((Ok $next) (gslt:follow-probe-route $next $rest $library $profile)) ($bad $bad))))
      ($bad $bad))))

(= (gslt:follow-probe $endpoint $route $library $settings)
   (gslt:follow-formed-probe $endpoint $route $library (gslt:route-profile $settings)))

(= (gslt:follow-formed-probe $endpoint $route $library $profile)
   (if (== (car-atom $route) via)
       (case (gslt:probe-point $endpoint $library $profile)
         (((Ok $point) (gslt:follow-probe-route $point (gslt:receipt-fields via $route) $library $profile))
          ($bad $bad)))
       (gslt:invalid "expected a route of stage maps" $route)))

(= (gslt:prepare-stage-probe $left $right $probe $library $profile)
   (case $probe
     (((probe $common $first $second)
       (case (Pair (gslt:follow-probe $left $first $library $profile)
                   (gslt:follow-probe $right $second $library $profile))
         (((Pair (Ok (StagePoint (StageProgram $a (Presented $q $lang $named) $program) (Object $a-sort) $from))
                 (Ok (StagePoint (StageProgram $b $target $text) (Object $b-sort) $to)))
           (if (and (gslt:same ($a $b) ($common $common)) (gslt:same $program $text))
               (Ok $lang (StageGoal $program (prove (gslt:probe-path-sort $a-sort $b-sort) $from ~>* $to)))
               (gslt:invalid "the routes must reach the same named stage and presentation" ($a $b $common))))
          ((Pair (Ok $point) $bad) $bad)
          ((Pair $bad $other) $bad))))
      ($bad (gslt:invalid "expected a common stage and two routes" $bad)))))

; A native path may retain a written collection while the observer uses
; its canonical carrier. Normalize the submitted exterior in that same
; program, then read the submitted proof itself. Never replace a chosen
; ordinal with the proof of another occurrence at the same endpoint.
(= (gslt:probe-exterior $program (prove $s $x ~>* $y) $profile)
   (let (Pair $from $to) (gslt:path-sorts $s)
     (case (gslt:probe-coordinate $program $from $x $profile)
       (((Ok $left)
         (case (gslt:probe-coordinate $program $to $y $profile)
           (((Ok $right) (Ok (prove $s $left ~>* $right))) ($bad $bad))))
        ($bad $bad)))))

; A computed judgment retains the written representative in its
; sequent. Compare its checked root in the same program while keeping
; the entire submitted derivation and all of its chosen premises.
(= (gslt:probe-board $program $goal $claim $receipt $profile)
   (if (or (gslt:map-section derivation $receipt) (gslt:map-section with-lemmas $receipt))
       (case (gslt:computation-root $receipt)
         (((Root $s $x ~>* $y $_ $_2)
           (case (gslt:probe-exterior $program (prove $s $x ~>* $y) $profile)
             (((Ok $read)
               (if (gslt:alpha-eq $goal $read) (Ok $claim)
                   (gslt:invalid "the computation proves a different exterior" $read)))
              ($bad $bad))))
          ($_3 (TransportPending stage-reading $claim))))
       (TransportPending stage-reading $claim)))

(= (gslt:read-probe-witness $program $goal $claim $profile)
   (case (gslt:run-stage-goal $program (read-proof $claim) $profile)
     ((((proof-reading (prove $s $x ~>* $y $_)) (proof checked (work $_2)))
       (if (gslt:alpha-eq $goal (prove $s $x ~>* $y)) (Ok $claim)
           (gslt:invalid "the path has different endpoints from the probe" $claim)))
      (((proof-reading $receipt) (proof checked (work $_3)))
       (gslt:probe-board $program $goal $claim $receipt $profile))
      ($other (gslt:replay-failure stage-replay $claim
                 "the path does not replay at the common stage" $other)))))

(= (gslt:written-probe $program $goal $statement $claim $profile)
   (case (gslt:probe-exterior $program $goal $profile)
     (((Ok $requested)
       (case (gslt:probe-exterior $program $statement $profile)
         (((Ok $actual)
           (if (gslt:alpha-eq $requested $actual)
               (gslt:read-probe-witness $program $requested $claim $profile)
               (gslt:invalid "the path has different endpoints from the probe" $claim)))
          ($bad $bad))))
      ($bad $bad))))

(= (gslt:check-probe-witness (StageGoal $program $goal) $claim $profile)
   (case $claim
     (((prove $sort $left ~>* $right $witness)
       (if (gslt:same $goal (prove $sort $left ~>* $right))
           (case (gslt:run-stage-goal $program (check-proof $claim) $profile)
             ((((proof checked (work $w))) (Ok $claim))
              ($other (gslt:replay-failure stage-replay $claim
                         "the path does not replay at the common stage" $other))))
           (gslt:written-probe $program $goal (prove $sort $left ~>* $right) $claim $profile)))
      ($bad (gslt:invalid "expected a native path claim" $bad)))))

; The reading belongs to the run. A replay may use more work but must
; use the same interpretation, chosen independently by the receiver.
(= (gslt:stage-search-natural $n)
   (if (== (get-type $n) Number) (and (>= $n 0) (== (floor-math $n) $n)) False))

(= (gslt:stage-reading $reading)
   (case $reading
     ((presentation True) (equational True)
      ((presented $listing) (if (== (get-metatype $listing) Expression)
                                (== (car-atom $listing) presentations) False))
      ($unknown False))))

(= (gslt:stage-work $work)
   (case $work
     (((work $n (internal $reading))
       (if (gslt:stage-reading $reading) (gslt:work-at-reading $n $reading)
           (gslt:invalid "expected a concrete internal reading" $work)))
      ($n (gslt:work-at-reading $n presentation)))))

(= (gslt:work-at-reading $n $reading)
   (if (gslt:stage-search-natural $n)
       (if (> $n 0) (Ok $n $reading) (gslt:invalid "stage search needs positive work" $n))
       (gslt:invalid "expected a natural work allowance" $n)))

; Only the caller supplies the function. Store the selected reading in
; the receipt, so the receiver can choose it independently at this stage.
(= (gslt:stage-plan $work)
   (case $work
     (((work $n (internal (by-stage $choose))) (gslt:work-at-reading $n (by-stage $choose)))
      ($fixed (gslt:stage-work $fixed)))))

; A probe selects the stage whose observation is being checked.
; Other probe forms supply their own projection to the same stage.
(= (gslt:probe-stage (probe $stage $left $right)) (some $stage))
(= (gslt:probe-stage (visit $stage $via)) (some $stage))

(= (gslt:at-probe $probe $work)
   (case (gslt:stage-plan $work)
     (((Ok $n (by-stage $choose))
       (case (gslt:probe-stage $probe)
         (((some $stage) (gslt:choose-reading $stage $choose $n))
          ($bad (gslt:invalid "expected a common stage or a visit" $probe)))))
      ($fixed $fixed))))

(= (gslt:choose-reading $stage $choose $n)
   (case (collapse ($choose $stage))
     ((($reading) (gslt:stage-work (work $n (internal $reading))))
      ($other (gslt:invalid "a stage needs exactly one internal reading" $stage)))))

(= (gslt:stage-allowance $n $reading)
   (if (== $reading presentation) $n (work $n (internal $reading))))
(= (gslt:stage-profile $n $reading)
   (case $reading
     (((presented $listing) (ListedProfile $n $listing))
      ($mode (gslt:format "budget={},internal={}" $n (repr $mode))))))

; A proof is data, including an equation edge whose head is reverse.
(: gslt:check-transform-stage-path (-> Atom %Undefined% %Undefined% %Undefined%))
(: gslt:check-transform-stage-path (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-stage-path $left $right $probe $claim $library $work)
   (case (gslt:at-probe $probe $work)
     (((Ok $n $reading)
       (gslt:check-at-probe $left $right $probe $claim $library (gslt:stage-profile $n $reading)))
      ($bad $bad))))

(: gslt:check-at-probe (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-at-probe $left $right $probe $claim $library $profile)
   (case (gslt:prepare-stage-probe $left $right $probe $library $profile)
     (((Ok $_ (StageGoal $program $goal))
       (let $path (gslt:given-data $claim)
         (case (gslt:proof-reader $probe $program $path $library)
           (((Ok $reader) (gslt:check-probe-witness (StageGoal $reader $goal) $path $profile))
            ($other $other)))))
      ($bad $bad))))

; A receipt selects a reader, never an authority. The receiver forms
; the endpoints and chooses its own stage and relation environment.
(= (gslt:proof-format $claim)
   (case $claim
     (((compatible $body) (gslt:proof-format $body))
      ((prove $_ $_1 $_2 $_3 (recorded $_4)) tree)
      ((derivation (conclusion $_5) (by $_6)) tree)
      ($other indexed))))
(= (gslt:proof-reader $probe $program $claim $library)
   (if (== (gslt:proof-format $claim) tree) (Ok $program)
       (let (some $stage) (gslt:probe-stage $probe)
         (case (gslt:compile-inference-stage $stage $library)
           (((Ok (StageProgram $_ $_1 $text)) (Ok $text)) ($bad $bad))))))

(= (gslt:stage-replay-work $probe $original $work)
   (case (Pair (gslt:stage-work $original) (gslt:at-probe $probe $work))
     (((Pair (Ok $a $used) (Ok $b $pinned))
       (if (gslt:same $used $pinned)
           (Ok $b (gslt:stage-profile $b $pinned))
           (gslt:invalid "the probe and receiver use different internal readings" ($used $pinned))))
      ((Pair (Ok $a $used) $bad) $bad)
      ((Pair $bad $other) $bad))))

(= (gslt:check-transform-stage-path (found (probe-at $index $original) (between $left $right) $probe $claim)
                                    $library $work)
   (case (gslt:given-data (found (probe-at $index $original) (between $left $right) $probe $claim))
     (((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($_ (case (gslt:stage-replay-work $probe $original $work)
            (((Ok $budget $profile) (gslt:check-at-probe $left $right $probe $claim $library $profile))
             ($bad $bad)))))))

; Recompute the vertices of a supplied path. The receiver chooses the
; trace fold. The proof supplies no vertices, only its firing choices.
(: gslt:inspect-stage-path (-> %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:inspect-stage-path $stage $incoming $library $work)
   (case (gslt:given-data $incoming)
     (((prove $types $x $op $y $witness)
       (if (gslt:member (repr $op) (gslt:tuple-list ("=" "~>" "~>*")))
           (case (gslt:stage-work $work)
             (((Ok $n $reading)
               (let* (($profile (gslt:stage-profile $n $reading))
                      ($question (prove $types $x $op $y)))
                 (case (gslt:compile-probe-stage $stage $library)
                   (((Ok (StageProgram $_ $_1 $program))
                     (stage:inspect $program $question $witness $profile))
                    ($bad $bad)))))
              ($bad $bad)))
           (gslt:invalid "expected equality, a step or a path" $op)))
      ($bad (gslt:invalid "expected a recorded path" $bad)))))

; Judgment queries can also have a producer of extra arguments.
; A bare collection at length zero is a closed value of its own
; declared sort. A wrapped constructor still requires its argument.
(= (stage:empty-carriers LNil) LNil)
(= (stage:empty-carriers (LCons $rule $more))
   (let $tail (stage:empty-carriers $more)
     (case (gslt:bare-carrier $rule)
       (((some $_) (LCons (gslt:rule-label $rule) $tail))
        (none $tail)))))
(= (gslt:language-candidates $lang $extra $args)
   (let* (($terms (gslt:language-terms $lang))
          ($constants (gslt:nullary-values (gslt:append (gslt:nullaries $terms) (stage:empty-carriers $terms)))))
     (gslt:dedup (gslt:append $extra (gslt:append $args $constants)))))

(= (gslt:prove-stage-probe $lang (StageGoal $program (prove $sort $left ~>* $right)) $profile)
   (case (heads:separate $lang $left $right)
     (((closed $keys) (stage-path absent))
      (none (gslt:search-stage-path $program $sort $left $right $profile)))))

(= (gslt:search-stage-path $program $sort $left $right $profile)
   (let $goal (prove $sort $left ~>* $right)
     (case (gslt:run-stage-goal $program $goal $profile)
       ((($witness (proof proved (work $w)))
         (gslt:check-probe-witness (StageGoal $program $goal)
           (gslt:share-computation (prove $sort $left ~>* $right $witness)) $profile))
        ; The declaration reader reports a finished negative as refused.
        (((proof refused (work $w))) (stage-path absent))
        (((proof absent (work $w))) (stage-path absent))
        (((proof unfinished (work $w))) (stage-path pending))
        (((proof undecided (work $w))) (stage-path pending))
        (() (stage-path pending))
        ($other $other)))))

(= (gslt:probe-transform-stage $left $right $probe $library $work)
   (case (gslt:at-probe $probe $work)
     (((Ok $n $reading)
       (let $profile (gslt:stage-profile $n $reading)
         (case (gslt:prepare-stage-probe $left $right $probe $library $profile)
           (((Ok $lang $goal) (gslt:prove-stage-probe $lang $goal $profile)) ($bad $bad)))))
      ($bad $bad))))

; A separation refers to one supplied common stage. A later extension
; can add a path, so growing search only stops for a positive witness.
(= (gslt:separate-transform-stage $left $right $probe $library $work)
   (gslt:stage-separation $left $right $probe $library $work discover))

(: gslt:check-transform-separation (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-separation $left $right $probe $proof $library $work)
   (gslt:stage-separation $left $right $probe $library $work (verify $proof)))

(: gslt:stage-separation (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom %Undefined%))
(= (gslt:stage-separation $left $right $probe $library $work $operation)
   (case (gslt:at-probe $probe $work)
     (((Ok $n $reading)
       (case (gslt:prepare-stage-probe $left $right $probe $library (gslt:stage-profile $n $reading))
         (((Ok $lang (StageGoal $program (prove $type $a ~>* $b)))
           (case (gslt:given-data $operation)
             ((discover (heads:separate $lang $a $b))
              ((verify (closed $keys))
               (if (heads:check $lang $a $b (gslt:tuple-list $keys))
                   (stage-path absent)
                   (gslt:invalid "the proposed invariant does not separate these endpoints" $keys)))
              ($bad (gslt:invalid "expected a closed family of constructors" $bad)))))
          ($bad $bad))))
      ($bad $bad))))

; Visit (index, level) where index + level is the current diagonal.
; A finite producer may offer several common-stage probes at one index.
(= (gslt:stage-probes-at $producer $index)
   (case $producer
     (((with-argument $generator $data) ($generator $data $index))
      ($function ($function $index)))))

(= (gslt:stage-samples $producer $index)
   (gslt:tuple-list (collapse (gslt:stage-probes-at $producer $index))))

(= (gslt:listed-probe $producer $index $probe)
   (if (gslt:stage-search-natural $index)
       (if (gslt:member (some $probe) (gslt:stage-samples $producer $index))
           (Ok)
           (gslt:invalid "the probe is absent from the supplied listing" $index))
       (gslt:invalid "expected a natural probe index" $index)))

; For a particular diagram the receiver supplies both the query and
; the listing. Every alternative at the cited index is eligible.
(: gslt:check-transform-stages
   (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-stages $probes $left $right $receipt $library $work)
   (case (gslt:given-data $receipt)
     (((found (probe-at $index $original) (between $a $b) $probe $claim)
       (if (gslt:same ($a $b) ($left $right))
           (case (gslt:listed-probe $probes $index $probe)
             (((Ok) (gslt:check-transform-stage-path $receipt $library $work))
              ($bad $bad)))
           (gslt:invalid "the receipt belongs to different endpoints" (between $a $b))))
      ($other (gslt:invalid "expected a stage path receipt" $other)))))

(= (gslt:try-probe (between $left $right) $probe $library $work)
   (case (gslt:probe-transform-stage $left $right $probe $library $work)
     (((Ok $claim) (Hit (between $left $right) $claim))
      ($other $other))))

(= (gslt:probe-alternatives LNil $query $library $work $index) none)
(= (gslt:probe-alternatives (LCons $value $rest) $query $library $work $index)
   (case $value
     (((gslt:bad $why $where) (gslt:invalid $why $where))
      ((some $probe)
       (case (gslt:try-at-probe $query $probe $library $index (gslt:at-probe $probe $work))
         (((found $at $question $visited $claim) (found $at $question $visited $claim))
          ($other (gslt:probe-alternatives $rest $query $library $work $index)))))
      ($other (gslt:probe-alternatives $rest $query $library $work $index)))))

(= (gslt:try-at-probe $query $probe $library $index (Ok $n $reading))
   (let $used (gslt:stage-allowance $n $reading)
     (case (gslt:try-probe $query $probe $library $used)
       (((Hit $question $claim) (found (probe-at $index $used) $question $probe $claim))
        ($other $other)))))

; The native step schedules its own missing inputs. A judgment may
; additionally request a finite supply from the visiting language.
(= (gslt:question-at $query $index)
   (case $query
     (((derive-at $point $supply)
       (let (Pair $visit $rank) (gslt:route-pair-at $index 0)
         (Pair $visit (derive-at $point $supply $rank))))
      ($other (Pair $index $other)))))

(= (gslt:stage-search-diagonal $probes $query $library $index $diagonal (Ok $unit $reading))
   (if (> $index $diagonal) none
       (let* (($work (gslt:stage-allowance (* $unit (+ 1 (- $diagonal $index))) $reading))
              ((Pair $visit $request) (gslt:question-at $query $index))
              ($sample (gslt:stage-samples $probes $visit)))
         (case (gslt:probe-alternatives $sample $request $library $work $visit)
           ((none (gslt:stage-search-diagonal $probes $query $library (+ $index 1) $diagonal (Ok $unit $reading)))
            ($found $found))))))

(= (gslt:stage-search-rounds $probes $query $library $current $last $unit)
   (if (> $current $last) (not-yet $current)
       (case (gslt:stage-search-diagonal $probes $query $library 0 $current $unit)
         ((none (gslt:stage-search-rounds $probes $query $library (+ $current 1) $last $unit))
          ($found $found)))))

(= (gslt:search-transform-stages $probes $left $right $library $rounds)
   (gslt:stage-search $probes (between $left $right) $library $rounds))

(= (gslt:stage-search $probes $query $library (rounds $first $last $unit))
   (if (and (gslt:stage-search-natural $first) (gslt:stage-search-natural $last))
       (case (gslt:stage-plan $unit)
         (((Ok $n $reading) (gslt:stage-search-rounds $probes $query $library $first $last (Ok $n $reading)))
          ($bad $bad)))
       (gslt:invalid "stage search needs natural rounds and positive work" (rounds $first $last $unit))))

; A positive observation needs only one route. The client supplies its
; predicate separately on both search and replay. Receipts contain data.
(= (gslt:visit-point $point (visit $stage $via) $library $profile)
   (case (gslt:follow-probe $point $via $library $profile)
     (((Ok (StagePoint (StageProgram $s (Presented $text $lang $named) $program) (Object $sort) $x))
       (if (gslt:same $s $stage) (Ok $program $lang $sort $x)
           (gslt:invalid "the route ends at a different stage" ($stage $s))))
      ($bad $bad))))

(= (gslt:reached-sort $annotation)
   (case $annotation (((sorts $before $after) $after) ($single $single))))

; One answer True accepts the term. Any other answer, also an Error, does not.
(= (gslt:observed $observer $stage $sort $value $budget)
   (case (collapse (case ($observer $stage $sort $value $budget) ((True True))))
     ((() False) ($_ True))))

(= (gslt:first-observation LNil $observer $stage $budget $goal $profile) none)
(= (gslt:first-observation (LCons $item $rest) $observer $stage $budget
                           (Start $program $sort $from) $profile)
   (case $item
     (((outcome (answer (at $result $y)))
       (if (gslt:observed $observer $stage $result $y $budget)
           (gslt:search-stage-path $program (gslt:probe-path-sort $sort $result) $from $y $profile)
           (gslt:first-observation $rest $observer $stage $budget (Start $program $sort $from) $profile)))
      ($other (gslt:first-observation $rest $observer $stage $budget (Start $program $sort $from) $profile)))))

(= (gslt:try-probe (seek $point $observer) (visit $stage $via) $library $work)
   (let* (((Ok $budget $mode) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $budget $mode)))
     (case (gslt:visit-point $point (visit $stage $via) $library $profile)
       (((Ok $program $lang $sort $from)
         (let* (($goal (reachable $sort $from))
                ($all (gslt:tuple-list (gslt:run-stage-goal $program $goal $profile)))
                ($start (Start $program $sort $from))
                ($result (gslt:first-observation $all $observer $stage $budget $start $profile)))
           (case $result
             (((Ok $claim) (Hit (from $point) $claim))
              ($other $other)))))
        ($bad $bad)))))

(= (gslt:observe-transform-stages $visits $point $observer $library $rounds)
   (gslt:stage-search $visits (seek $point $observer) $library $rounds))

(: gslt:check-visited-path
   (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-visited-path $point (visit $stage $via) $observer
                            (prove $types $x ~>* $y $witness) $library (AtWork $budget $profile))
   (case (gslt:visit-point $point (visit $stage $via) $library $profile)
     (((Ok $program $lang $sort $from)
       (let* (($result (gslt:reached-sort $types))
              ($goal (StageGoal $program (prove (gslt:probe-path-sort $sort $result) $from ~>* $y))))
         (case (gslt:check-probe-witness $goal (prove $types $x ~>* $y $witness) $profile)
           (((Ok $claim)
             (if (gslt:observed $observer $stage $result $y $budget) (Ok $claim)
                 (gslt:invalid "the observation did not accept the reached term" $y)))
            ($bad $bad)))))
      ($bad $bad))))

(: gslt:check-transform-observation
   (-> %Undefined% %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-observation $visits $point $observer $receipt $library $work)
   (case (gslt:given-data $receipt)
     (((found (probe-at $index $original) (from $input) (visit $stage $via)
              (prove $types $x ~>* $y $witness))
       (if (gslt:same $point $input)
           (case (gslt:listed-probe $visits $index (visit $stage $via))
             (((Ok)
               (case (gslt:stage-replay-work (visit $stage $via) $original $work)
                 (((Ok $budget $profile)
                   (gslt:check-visited-path $point (visit $stage $via) $observer
                     (prove $types $x ~>* $y $witness) $library (AtWork $budget $profile)))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:invalid "the receipt belongs to a different starting point" $input)))
      ($other (gslt:invalid "expected a stage observation receipt" $other)))))

; A judgment point carries every argument in declaration order. It may
; be well formed at its stage even if it is only derivable later.
(= (gslt:form-judgment-point (StageProgram $stage (Presented $text $lang $named) $program) $claim $profile)
   (case (gslt:index-of (gslt:claim-name $claim) (gslt:judgment-names (gslt:probe-declarations $named)) 0)
     (((some $index)
       (case (stage:form-claim $lang $named $claim $profile)
         (((Found formed $_ $w)
           (Ok (StagePoint (StageProgram $stage (Presented $text $lang $named) $program)
                 (Claim $index) $claim)))
          ((Exhausted $_2) (gslt:invalid "the judgment is not formed at its stage" $claim))
          ($other (TransportPending judgment-formation $claim)))))
      (none (gslt:invalid "the stage has no such judgment" (car-atom $claim))))))

(= (gslt:claim-image-target $judgments $index $head $named)
   (case $judgments
     (((Indexed $modes $_ $_2)
       (let $target (gslt:stage-judgment-position $modes $index)
         (case (gslt:bad-in $target)
           ((none (gslt:get-or (gslt:nth (gslt:judgment-names (gslt:probe-declarations $named)) $target)
                               (gslt:bad "no receiving judgment at this position" $target)))
            ((some $bad) $bad)))))
      ($entries (gslt:get-or (gslt:lookup-type $entries $head) $head)))))

; A point and a generic judgment are transported by the same action.
; First map the terms and then instantiate the receiving argument list.
(= (gslt:claim-image $map $index $head $args $named $ambient $profile)
   (let* (($image (gslt:claim-image-target (gslt:interp-judgments $map) $index $head $named))
          ($name (gslt:judgment-target $image))
          ($values (gslt:stage-term-arguments $map LNil $ambient $args))
          ($images (gslt:render-image-fields $image $values)))
     (case (gslt:bad-in ($name $images))
       (((some $bad) $bad)
        (none
         (case (gslt:normalize-equation-term (gslt:tagged $name $images) $ambient $profile)
           (((Ok $value) (Ok $name $value)) ($bad $bad))))))))

(= (gslt:probe-image $map (Claim $index) $claim
                    (StageProgram $stage (Presented $text $lang $named) $program) $profile)
   (let ($head $args) (decons-atom $claim)
     (case (gslt:claim-image $map $index (gslt:judgment-label $head) (gslt:tuple-list $args) $named 0 $profile)
       (((Ok $name $value) (gslt:form-judgment-point
           (StageProgram $stage (Presented $text $lang $named) $program) $value $profile))
        ($bad $bad)))))

(= (gslt:visit-judgment $point $visit $library $settings)
   (gslt:visit-formed-judgment $point $visit $library (gslt:route-profile $settings)))

(= (gslt:visit-formed-judgment (at $stage $claim) (visit $target $route) $library $profile)
   (case (gslt:compile-probe-stage $stage $library)
     (((Ok $program)
       (case (gslt:form-judgment-point $program $claim $profile)
         (((Ok $point)
           (case (gslt:follow-probe-route $point (gslt:receipt-fields via $route) $library $profile)
             (((Ok (StagePoint (StageProgram $end $source $text) (Claim $index) $image))
               (if (and (gslt:same $target $end) (== (car-atom $route) via))
                   (Ok (StageProgram $end $source $text) $image)
                   (gslt:invalid "the judgment route ends at a different stage" ($target $end))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; A formation compares two terms and infers the remaining indices. A
; local hypothesis can supply the other fields given its subject.
(= (gslt:formation-choices LNil) LNil)
(= (gslt:formation-choices (LCons (dformation $type $head) $rest))
   (LCons ($head (0 1)) (gslt:formation-choices $rest)))

(= (gslt:hypothesis-choices LNil $families $seen) LNil)
(= (gslt:hypothesis-choices (LCons (djudgment $name $types $arity $obs) $rest) $families $seen)
   (let $tail (gslt:hypothesis-choices $rest $families $seen)
     (if (and (and (== $obs ordinary) (> $arity 1))
              (and (gslt:member $name $families) (gslt:is-none (gslt:lookup-type $seen $name))))
         (LCons ($name (0)) $tail)
         $tail)))

(= (gslt:inference-choices (gvalue $items $exports $origins $collections $bare))
   (let* (((JudgmentPresentation $modes $rules $families) (gslt:judgment-presentation $items))
          ($formations (gslt:declaration-bodies (gslt:declarations-of-kind formation $items)))
          ($fixed (gslt:dedup (gslt:formation-choices $formations))))
     (gslt:list-to-tuple (gslt:append $fixed
       (gslt:hypothesis-choices (gslt:declaration-bodies $modes) $families $fixed)))))

; Only the proof value travels. Check it at all the original ports of
; the receiving language, independently of the search input positions.
(: gslt:replay-claim (-> %Undefined% %Undefined% Atom %Undefined% %Undefined%))
(= (gslt:replay-claim $program $claim $submitted $profile)
   (case (gslt:given-data $submitted)
     (((gslt:invalid $why $where) (gslt:invalid $why $where))
      ($proof
       (case $program
         (((StageActions $_ $lang $named $rows) (stage:check-in $lang $named $rows $claim $proof $profile))
          ($text
           (case (gslt:run-written-goal $text (read-judgment $proof (conclusion $claim)) $profile)
             ((((judgment-proof checked $root)) (Ok (gslt:claim-result $claim $root)))
              (((judgment-proof invalid)) (gslt:invalid "the derivation does not establish this judgment" $claim))
              ($other (TransportPending judgment-proof $claim)))))))))))

; Skip administrative events without interpreting their labels.
(: gslt:find-derivation (-> Atom %Undefined%))
(= (gslt:find-derivation $events)
   (if (== (size-atom $events) 0) none
       (let ($item $rest) (decons-atom $events)
         (if (== (car-atom $item) derivation) (some $item) (gslt:find-derivation $rest)))))

(= (gslt:publish-derivation $declared $claim $candidate $profile)
   (case $candidate
     (((some $proof)
       (case (gslt:replay-claim $declared $claim $proof $profile)
         (((Ok $root) (Ok $proof)) ($bad $bad))))
      ($other $other))))

; The written page fixes the syntax action. The linked page includes
; any given relation at its declared ports for both discovery and replay.
(= (stage:environment (StageActions $_ $_1 $_2 $rows)) $rows)
(= (stage:linked (StageActions $_ $_1 $page $_2)) $page)

(= (gslt:derive-at (StageProgram $stage (Presented $raw $lang $page) $declared) $claim $choices $profile)
   (gslt:publish-derivation $declared $claim (stage:discover $lang (stage:linked $declared) (stage:environment $declared) $claim $choices $profile) $profile))

(= (gslt:try-inputs $image $claim $previous $choices $profile)
   (if (or (== $choices ()) (gslt:same $choices $previous)) none
       (gslt:derive-at $image $claim $choices $profile)))

(= (gslt:discover-judgment (StageProgram $stage (Presented $raw $lang $named) $program) $claim $profile)
   (let $image (StageProgram $stage (Presented $raw $lang $named) $program)
     (case (gslt:derive-at $image $claim () $profile)
       ((none (let $choices (gslt:inference-choices $named)
                (case (gslt:try-inputs $image $claim () $choices $profile)
                  ((none (gslt:try-inputs $image $claim $choices (gslt:flow-choices $lang $named) $profile))
                   ($answer $answer)))))
        ($result $result)))))

; Choices of input positions can disagree between two occurrences of the
; same premise. A finite supply may suggest values to the original rules.
; Nothing from the supply is consulted on replay.
(= (gslt:nullary-values LNil) LNil)
(= (gslt:nullary-values (LCons $name $rest))
   (LCons (cons-atom $name ()) (gslt:nullary-values $rest)))

(= (gslt:candidate-values $supply (StageProgram $stage (Presented $text $lang $named) $program) $claim $rank)
   (let* ((($head $args) (decons-atom $claim))
          ($terms (gslt:language-terms $lang))
          ($extra (if (== $supply none) (gslt:closed-values $terms $rank)
                      (gslt:tuple-list (collapse ($supply $stage $claim $rank))))))
     (gslt:language-candidates $lang $extra (gslt:tuple-list $args))))

(= (gslt:try-values (StageProgram $stage $source $declared) $claim LNil $profile) none)
(= (gslt:try-values (StageProgram $stage (Presented $text $lang $page) $declared)
                      $claim (LCons $first $rest) $profile)
   (let $terms (LCons $first $rest)
     (gslt:publish-derivation $declared $claim (stage:with-inputs $lang (stage:linked $declared) (stage:environment $declared) $claim $terms $profile) $profile)))

(= (gslt:try-judgment $point $visit $supply $library $rank $profile)
   (case (gslt:visit-judgment $point $visit $library $profile)
     (((Ok $program $claim)
       (case (gslt:discover-judgment $program $claim $profile)
         ((none (gslt:try-values $program $claim
                   (gslt:candidate-values $supply $program $claim $rank) $profile))
          ($result $result))))
      ($bad $bad))))

(= (gslt:try-probe (derive-at $point $supply $rank) $visit $library $work)
   (let* (((Ok $budget $mode) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $budget $mode)))
     (case (gslt:try-judgment $point $visit $supply $library $rank $profile)
       (((Ok $receipt) (Hit (judgment-at $point) $receipt))
        ($bad $bad)))))

; An occurrence-sensitive client asks for the native derivation at
; the visited stage. Check it with the original ports before sending.
(= (gslt:try-probe (indexed-at $point) $visit $library $work)
   (let* (((Ok $budget $mode) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $budget $mode)))
     (case (gslt:visit-judgment $point $visit $library $profile)
       (((Ok (StageProgram $stage $_ $_1) $claim)
         (case (gslt:compile-inference-stage $stage $library)
           (((Ok (StageProgram $_2 $_3 $text))
             (let* (($events (gslt:run-written-goal $text (derive $claim) $profile))
                    ($found (gslt:find-derivation $events)))
               (case (gslt:publish-derivation $text $claim $found $profile)
                 (((Ok $receipt) (Hit (judgment-at $point) $receipt))
                  ($other $other)))))
            ($issue $issue))))
        ($bad $bad)))))

(= (gslt:derive-transform-stages $visits $point $library $rounds)
   (gslt:derive-transform-stages $visits $point none $library $rounds))
(= (gslt:derive-transform-stages $visits $point $supply $library $rounds)
   (gslt:stage-search $visits (derive-at $point $supply) $library $rounds))

(: gslt:check-visited-judgment
   (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-visited-judgment $point $visit $proof $library $profile)
   (case (gslt:visit-judgment $point $visit $library $profile)
     (((Ok (StageProgram $stage $source $declared) $claim)
       (case (gslt:proof-reader $visit $declared (gslt:given-data $proof) $library)
         (((Ok $reader) (gslt:replay-claim $reader $claim $proof $profile))
          ($other $other))))
      ($bad $bad))))

(: gslt:check-transform-derivation
   (-> %Undefined% %Undefined% Atom %Undefined% %Undefined% %Undefined%))
(= (gslt:check-transform-derivation $visits $point $receipt $library $work)
   (case (gslt:given-data $receipt)
     (((found (probe-at $index $original) (judgment-at $input) $visit $proof)
       (if (gslt:same $point $input)
           (case (gslt:listed-probe $visits $index $visit)
             (((Ok)
               (case (gslt:stage-replay-work $visit $original $work)
                 (((Ok $n $profile)
                   (gslt:check-visited-judgment $point $visit $proof $library $profile))
                  ($bad $bad))))
              ($bad $bad)))
           (gslt:invalid "the derivation belongs to a different question" $input)))
      ($other (gslt:invalid "expected a stage derivation" $other)))))
