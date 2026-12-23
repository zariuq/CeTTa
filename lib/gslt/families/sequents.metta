; Open consequences at a common stage.
;
;   (sequent-at (assumptions (at S (context (binding @0 "Even")) (even @0)))
;                (at T (context (binding @0 "Nat")) (nat ("Step" @0))))
;
; Each point gives its own stage and caller telescope. Use (at S CLAIM)
; for an empty telescope. The routes must carry all the telescopes to a
; single telescope. Hypotheses keep their positions, even when two of
; their images are equal. No extra inference rule is introduced.

(= (ind:goal (sequent-at $given $claim)) (entails $given $claim))
(= (ind:ask (sequent-at $given $claim) $depth) (sequent-at $given $claim))

(= (seq:bindings LNil) True)
(= (seq:bindings (LCons $entry $rest))
   (case $entry
     (((binding $name $sort) (seq:bindings $rest))
      ($other False))))

; An explicit assignment carries each source binding to a term of
; the receiving language, for example
;   (at S (into (context (binding @4 "Nat"))
;               (assign @0 "Even" @4) (assign @1 "Even" @4)) (even @1)).
; Each source variable is declared once. The receiver checks the whole
; assignment, including any variable omitted by the requested judgment.
(= (seq:assignments LNil) (Ok LNil LNil))
(= (seq:assignments (LCons $entry $rest))
   (case $entry
     (((assign $name $sort $term)
       (case (seq:assignments $rest)
         (((Ok $bindings $terms)
           (Ok (LCons (binding $name $sort) $bindings) (LCons $term $terms)))
          ($bad $bad))))
      ($bad (gslt:refused "a frame assignment needs a source name, its sort and its image" $bad)))))

(= (seq:telescope $scope)
   (case (ind:fields context $scope)
     (((Ok $bindings) (seq:bindings $bindings)) ($bad False))))

(= (seq:explicit $stage $scope $claim)
   (case (ind:fields into $scope)
     (((Ok (LCons $target $values))
       (if (seq:telescope $target)
           (case (seq:assignments $values)
             (((Ok $bindings $images)
               (Ok $stage (gslt:tagged context $bindings) (Into $target $images) $claim))
              ($bad $bad)))
           (gslt:refused "an assignment must name its receiving telescope" $target)))
      ($bad (gslt:refused "expected a caller telescope or a typed frame assignment" $scope)))))

(= (seq:point $point)
   (case $point
     (((at $stage $claim) (Ok $stage (context) none $claim))
      ((at $stage $scope $claim)
       (if (seq:telescope $scope) (Ok $stage $scope none $claim) (seq:explicit $stage $scope $claim)))
      ($bad (gslt:refused "expected a judgment at a stage" $point)))))

; All uses from one origin must use the same caller and substitution.
(= (seq:points LNil $seen) True)
(= (seq:points (LCons $point $rest) $seen)
   (case (seq:point $point)
     (((Ok $stage $scope $images $claim)
       (if (and (== (get-metatype $claim) Expression) (not (== $claim ())))
           (case (gslt:lookup-type $seen $stage)
             ((none (seq:points $rest (LCons ($stage (Pair $scope $images)) $seen)))
              ((some $old) (and (gslt:alpha-eq $old (Pair $scope $images)) (seq:points $rest $seen)))))
           False))
      ($bad False))))

(= (seq:question $given $claim)
   (case (ind:fields assumptions $given)
     (((Ok $points) (seq:points (LCons $claim $points) LNil)) ($bad False))))

(= (seq:visits LNil $tip $legs) (Ok LNil))
(= (seq:visits (LCons $point $rest) $tip $legs)
   (case (seq:point $point)
     (((Ok $stage $scope $images $claim)
       (case (ind:visit $stage $tip $legs)
         (((Ok $visit)
           (case (seq:visits $rest $tip $legs)
             (((Ok $more) (Ok (LCons $visit $more)))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:probe $given $claim $tip $legs)
   (case (ind:fields assumptions $given)
     (((Ok $points)
       (case (seq:visits (LCons $claim $points) $tip $legs)
         (((Ok $visits) (Ok (gslt:tagged visits $visits)))
          ($bad $bad))))
      ($bad $bad))))

; Check the full declaration before taking each arrow. Otherwise a
; noninjective sort map could make an ill-formed input appear valid.
; Keep a quoted head throughout a telescope. Even an inert request
; could match a host equation after substituting for its variables.
(= (seq:form (StageProgram $stage $source $program) $scope $claim $profile)
   (let $world (StageProgram $stage $source $program)
     (case (gslt:index-of (gslt:claim-name $claim) (ind:judgments $world) 0)
       (((some $mode)
         (case (gslt:run-stage-goal $program (form-sequent $scope $claim) $profile)
           ((((formed-judgment $full))
             (Ok (StagePoint $world (ScopedClaim $scope $mode)
                   (gslt:prepend-field (gslt:claim-name $claim) (cdr-atom $full)))))
            (((queried $head refused)) (gslt:refused "the judgment is not formed in this telescope" $claim))
            ($other (TransportPending sequent-formation $claim)))))
        (none (gslt:refused "the stage has no such judgment" (car-atom $claim)))))))

(= (seq:carry $map LNil $profile) (Ok LNil))
(= (seq:carry $map (LCons (binding $name $sort) $tail) $profile)
   (case (gslt:sort-image $map $sort $profile)
     (((Ok $type)
       (case (seq:carry $map $tail $profile)
         (((Ok $more) (Ok (LCons (binding $name $type) $more)))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:codomain $map $scope $profile)
   (case (seq:carry $map (gslt:receipt-fields context $scope) $profile)
     (((Ok $bindings) (Ok (gslt:tagged context $bindings)))
      ($bad $bad))))

(= (gslt:probe-image $map (ScopedClaim $scope $mode) $claim
                    (StageProgram $stage (Presented $q $lang $named) $text) $profile)
   (let ($head $args) (decons-atom $claim)
     (case (seq:codomain $map $scope $profile)
       (((Ok $mapped)
         (case (gslt:claim-image $map $mode (gslt:judgment-label $head) (gslt:tuple-list $args) $named 0 $profile)
           (((Ok $name $value) (seq:form (StageProgram $stage (Presented $q $lang $named) $text)
               $mapped $value $profile))
            ($bad $bad))))
        ($bad $bad)))))

; Sorts in a telescope can depend on previous arguments. Applications
; introduced by substitution are evaluated with the native binder.
(= (seq:substitution $program $target LNil LNil $done $profile) (Ok $done))
(= (seq:substitution $program $target (LCons (binding $name $sort) $tail) (LCons $v $vs) $done $profile)
   (case (gslt:instantiate-scope $done $sort $profile)
     (((Ok $type)
       (case (gslt:run-stage-goal $program (form-term $target $type $v) $profile)
         ((((formed-term $s $value))
           (seq:substitution $program $target $tail $vs (LCons ($name $value) $done) $profile))
          (((queried form-term refused)) (gslt:refused "the assignment does not preserve the sort" ($name $type $v)))
          ($other (TransportPending sequent-assignment $name)))))
      ($bad $bad))))

(= (seq:assign $world $scope none $claim $profile) (Ok $world $scope $claim))
(= (seq:assign (StageProgram $stage $source $program) $scope (Into $target $terms) $claim $profile)
   (case (seq:substitution $program $target (gslt:receipt-fields context $scope) $terms LNil $profile)
     (((Ok $subst)
       (case (gslt:instantiate-scope $subst $claim $profile)
         (((Ok $result)
           (case (seq:form (StageProgram $stage $source $program) $target $result $profile)
             (((Ok (StagePoint $world $_ $value)) (Ok $world $target $value))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:visit $point (visit $tip $route) $library $profile)
   (case (seq:point $point)
     (((Ok $stage $scope $images $claim)
       (case (gslt:compile-probe-stage $stage $library)
         (((Ok $program)
           (case (seq:form $program $scope $claim $profile)
             (((Ok $formed)
               (case (gslt:follow-probe-route $formed (gslt:receipt-fields via $route) $library $profile)
                 (((Ok (StagePoint (StageProgram $end $source $text) (ScopedClaim $frame $index) $image))
                   (if (gslt:same $tip $end)
                       (seq:assign (StageProgram $end $source $text) $frame $images $image $profile)
                       (gslt:refused "the sequent route misses its receiving stage" $tip)))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:images LNil LNil $target $scope $library $profile) (Ok LNil))
(= (seq:images (LCons $point $points) (LCons $visit $visits) $target $scope $library $profile)
   (case (seq:visit $point $visit $library $profile)
     (((Ok $world $frame $claim)
       (if (and (gslt:same $world $target) (gslt:alpha-eq $frame $scope))
           (case (seq:images $points $visits $target $scope $library $profile)
             (((Ok $tail) (Ok (LCons $claim $tail)))
              ($bad $bad)))
           (gslt:refused "assumptions and conclusion need one receiving stage and telescope" $point)))
      ($bad $bad))))

; A family identifies the judgment of an assumption. Its declaration
; alone proves nothing. The native context supplies the individual fact.
(= (seq:families $prefix $n LNil) (Families "" LNil))
(= (seq:families $prefix $n (LCons $claim $rest))
   (let* ((($head $args) (decons-atom $claim))
          ($name (format-args "{}{}" ($prefix $n)))
          ((Families $suffix $context) (seq:families $prefix (+ $n 1) $rest))
          ($entry (gslt:prepend-field (parse $name) $args)))
     (Families (gslt:format "(family {} {})\n{}" $name (gslt:judgment-label $head) $suffix)
       (LCons (given $entry) $context))))

(= (seq:prepare (StageProgram $stage (Presented $q $lang (gvalue $items $exports $origins $collections $bare)) $text)
                $scope $claims $goal)
   (let* (((JudgmentPresentation $modes $rules $families) (gslt:judgment-presentation $items))
          ($used (gslt:append $families
                  (gslt:append (gslt:transform-rule-names $items)
                    (gslt:judgment-names (gslt:declaration-bodies $modes)))))
          ((Families $extra $entries) (seq:families (gslt:unused-rule-prefix "Given" $used) 0 $claims))
          ($bindings (gslt:receipt-fields context $scope))
          ($context (gslt:tagged context (gslt:append $bindings $entries))))
     (Ok (Sequent (str:concat $text $extra) $context $goal))))

; Visits are recomputed by the family reader from the selected cone.
(= (seq:at $given $claim $probe $library $profile)
   (let* (($raw (gslt:route-profile $profile))
          ($points (gslt:receipt-fields assumptions $given))
          ((LCons $root $rest) (gslt:receipt-fields visits $probe)))
     (case (seq:visit $claim $root $library $raw)
       (((Ok $world $scope $goal)
         (case (seq:images $points $rest $world $scope $library $raw)
           (((Ok $images) (seq:prepare $world $scope $images $goal)) ($bad $bad))))
        ($bad $bad)))))

; A malformed node can fail while reading the submitted derivation,
; before the kernel can emit (sequent-proof invalid). Exhaustion,
; lost resources and an undecided sequent leave the question open.
(: seq:failure (-> %Undefined% Atom %Undefined%))
(= (seq:failure $goal $result)
   (case (gslt:as-data $result)
     (((Error $_ $message)
       (if (and (str:starts-with $message "error: ") (not (str:ends-with $message "out of memory")))
           (gslt:refused "the sequent receipt cannot be read" $message)
           (TransportPending sequent-proof $goal)))
      (((sequent-proof stale)) (gslt:refused "stale sequent receipt" $goal))
      ($_2 (TransportPending sequent-proof $goal)))))

(: seq:check (-> %Undefined% Atom %Undefined% %Undefined%))
(= (seq:check (Sequent $program $context $goal) $proof $profile)
   (case (gslt:run-stage-goal $program (read-sequent $context $proof (conclusion $goal)) $profile)
     ((((sequent-proof checked $root)) (Ok $root))
      (((sequent-proof invalid)) (gslt:refused "the proof does not establish this sequent" $goal))
      ($other (seq:failure $goal $other)))))

(= (gslt:try-probe (sequent-at $given $claim) $probe $library $work)
   (let* (((Ok $n $reading) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $n $reading)))
     (case (seq:at $given $claim $probe $library $profile)
       (((Ok (Sequent $program $context $goal))
         (let $trace (gslt:run-stage-goal $program (derive-sequent $context $goal) $profile)
           (case (gslt:find-derivation $trace)
             (((some $proof)
               (case (seq:check (Sequent $program $context $goal) $proof $profile)
                 (((Ok $_) (Hit (sequent-at $given $claim) $proof)) ($bad $bad))))
              (none none)))))
        ($bad $bad)))))

(= (ind:replay (sequent-at $given $claim) $probe $proof $library $profile)
   (case (seq:at $given $claim $probe $library $profile)
     (((Ok $sequent) (seq:check $sequent $proof $profile)) ($bad $bad))))

; Assumptions of a sequent add one family per occurrence after the
; declared families. Both sides use the same positions, even if the
; surrounding declarations have changed or two assumptions coincide.
(= (seq:origins LNil $i) LNil)
(= (seq:origins (LCons $point $rest) $i)
   (LCons (assumed $i) (seq:origins $rest (+ $i 1))))

(= (seq:read (Sequent $program $context $goal) $proof $profile)
   (case (gslt:receipt-result (gslt:tuple-list
           (gslt:run-stage-goal $program
             (read-sequent $context $proof (instances scopes computations citations definitions)) $profile)))
     ((((sequent-proof checked $root) $instances $frames $computations $readings)
       (let (ReceiptParts $definitions $body) (gslt:receipt-parts $proof)
         (Ok (gslt:receipt-fields context (gslt:proof-context $root))
           (gslt:observed-derivation $body $instances $frames $computations
             (SourceProofs $definitions (gslt:receipt-fields definitions $readings))))))
      (((sequent-proof invalid)) (gslt:refused "the sequent does not replay" $goal))
      ($other (seq:failure $goal $other)))))

(= (seq:image (CompiledRoute $map $_ $_2) $origins $ambient $proof
     (SourceDerivation $_3 $_4 $_5 $computations (SourceProofs $_6 $readings)) $profile)
   (let* (((Indexed $modes $families $rules) (gslt:interp-judgments $map))
          ($extended (gslt:interp-with-judgments $map
            (Indexed $modes (gslt:extend-proof-positions $families $origins) $rules)))
          ($image (gslt:stage-receipt $extended $computations $readings $proof)))
     (case (gslt:bad-in $image)
       ((none (Ok $map $image)) ((some $bad) $bad)))))

(= (seq:image (TheoryMapWitnesses
        (MapSource $map $_ $rules (ScopeBoundary $family-limit $rule-limit
          (ContextImages $modes $families $prefix)) $calculus) $_2 $_3 $proofs)
     $origins $ambient $proof $source $profile)
   (let* (($all (gslt:extend-proof-positions $families $origins))
          ($boundary (ScopeBoundary $family-limit $rule-limit (ContextImages $modes $all $prefix)))
          ($target (gslt:stage-hypotheses $map $modes $all $ambient)))
     (case (gslt:bad-in $target)
       ((none
         (case (gslt:instantiate-scope LNil (gslt:tagged context $target) $profile)
           (((Ok $context)
             (case (gslt:image-receipt (gslt:compose-in-context
                      (ProofMap $map $rules $proofs $boundary $calculus)
                      $source (gslt:receipt-fields context $context) $profile))
               (((Ok $result) (Ok $map $result)) ($bad $bad))))
            ($bad $bad))))
        ((some $bad) $bad)))))

; A caller assignment has two boundaries. Its domain names and sorts
; belong to the origin and stay fixed. Its codomain telescope and the
; assigned terms are in the language at the tip of the current route.
(= (seq:push-values $map LNil $profile) (Ok LNil))
(= (seq:push-values $map (LCons (assign $x $sort $term) $rest) $profile)
   (let $image (gslt:stage-written-term $map $term)
     (case (gslt:bad-in $image)
       ((none
         (case (gslt:normalize-equation-term $image 0 $profile)
           (((Ok $value)
             (case (seq:push-values $map $rest $profile)
               (((Ok $tail) (Ok (LCons (assign $x $sort $value) $tail)))
                ($bad $bad))))
            ($bad $bad))))
        ((some $bad) $bad)))))

(= (seq:push-point $map $point $profile)
   (case $point
     (((at $origin $scope $claim)
       (if (seq:telescope $scope) (Ok $point)
           (let (LCons $target $assignments) (gslt:receipt-fields into $scope)
             (case (seq:codomain $map $target $profile)
               (((Ok $context)
                 (case (seq:push-values $map $assignments $profile)
                   (((Ok $values)
                     (let $to (gslt:prepend-field into (gslt:tagged $context $values))
                       (Ok (at $origin $to $claim))))
                    ($bad $bad))))
                ($bad $bad))))))
      ($closed (Ok $closed)))))

(= (seq:push-points $map LNil $profile) (Ok LNil))
(= (seq:push-points $map (LCons $p $ps) $profile)
   (case (seq:push-point $map $p $profile)
     (((Ok $q)
       (case (seq:push-points $map $ps $profile)
         (((Ok $qs) (Ok (LCons $q $qs))) ($bad $bad))))
      ($bad $bad))))

(= (seq:continue $end $hop (visit $tip $via))
   (visit $end (gslt:tagged via (gslt:append (gslt:receipt-fields via $via) (LCons $hop LNil)))))

; The source receipt already proves the requested sequent. Read its
; actual assignments, transform its proof, and check the new conclusion
; using the images of the same caller and assumptions at each hop.
(= (seq:carry-proof $question $here $probe LNil $proof $library $profile)
   (ArrivedSequent $here $question $proof))
(= (seq:carry-proof (sequent-at $given $claim) $here $probe (LCons $hop $tail) $proof $library $profile)
   (case (seq:at $given $claim $probe $library $profile)
     (((Ok $before)
       (case (seq:read $before $proof $profile)
         (((Ok $ambient $source)
           (case (gslt:route-arrow $here $hop $library)
             (((Ok $there $written)
               (case (ind:hop-action $here $there $written $library $profile)
                 (((Action $action $_ $_2)
                   (seq:advance $action $given $claim $probe $hop $tail $there
                     $proof $ambient $source $library $profile))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:advance $action $given $claim $probe $hop $tail $there $proof $ambient $source $library $profile)
   (let* (($points (gslt:receipt-fields assumptions $given))
          ($origins (seq:origins $points 0))
          (($tag $visits) (decons-atom $probe))
          ($next (gslt:prepend-field visits (map-atom $visits $v (seq:continue $there $hop $v)))))
     (case (seq:image $action $origins $ambient $proof $source $profile)
       (((Ok $map $result)
         (case (seq:push-points $map (LCons $claim $points) $profile)
           (((Ok (LCons $goal $images))
             (let $assumptions (gslt:tagged assumptions $images)
               (case (seq:at $assumptions $goal $next $library $profile)
                 (((Ok $after)
                   (case (seq:check $after $result $profile)
                     (((Ok $_) (seq:carry-proof (sequent-at $assumptions $goal)
                                $there $next $tail $result $library $profile))
                      ($bad $bad))))
                  ($bad $bad)))))
            ($bad $bad))))
        ($bad $bad)))))
