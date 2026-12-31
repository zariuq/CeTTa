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

(= (seq:slot $name)
   (let $text (repr $name)
     (if (and (str:starts-with $text "@") (> (str:byte-length $text) 1))
         (let $index (parse (str:byte-slice $text 1 (str:byte-length $text)))
           (if (price:natural $index) (gslt:same $name (gslt:scope-name-atom $index)) False))
         False)))
(= (seq:bindings LNil $used) True)
(= (seq:bindings (LCons $entry $rest) $used)
   (case $entry
     (((binding $name $sort)
       (if (and (seq:slot $name) (not (gslt:member $name $used)))
           (seq:bindings $rest (LCons $name $used)) False))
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
      ($bad (gslt:invalid "a frame assignment needs a source name, its sort and its image" $bad)))))

(= (seq:telescope $scope)
   (case (ind:fields context $scope)
     (((Ok $bindings) (seq:bindings $bindings LNil)) ($bad False))))

(= (seq:explicit $stage $scope $claim)
   (case (ind:fields into $scope)
     (((Ok (LCons $target $values))
       (if (seq:telescope $target)
           (case (seq:assignments $values)
             (((Ok $bindings $images)
               (if (seq:bindings $bindings LNil)
                   (Ok $stage (gslt:tagged context $bindings) (Into $target $images) $claim)
                   (gslt:invalid "a scope needs distinct nominal binders" $scope)))
              ($bad $bad)))
           (gslt:invalid "an assignment must name its receiving telescope" $target)))
      ($bad (gslt:invalid "expected a caller telescope or a typed frame assignment" $scope)))))

(= (seq:point $point)
   (case $point
     (((at $stage $claim) (Ok $stage (context) none $claim))
      ((at $stage $scope $claim)
       (if (seq:telescope $scope) (Ok $stage $scope none $claim) (seq:explicit $stage $scope $claim)))
      ($bad (gslt:invalid "expected a judgment at a stage" $point)))))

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
(= (seq:form (StageProgram $stage (Presented $q $lang $page) $program) $scope $claim $profile)
   (let $world (StageProgram $stage (Presented $q $lang $page) $program)
     (case (gslt:index-of (gslt:claim-name $claim) (ind:judgments $world) 0)
       (((some $mode)
         (case (stage:form-at $lang $page (gslt:receipt-fields context $scope) $claim $profile)
           (((Found formed $_ $_1) (Ok (StagePoint $world (ScopedClaim $scope $mode) $claim)))
            ((Exhausted $_2) (gslt:invalid "the judgment is not formed in this telescope" $claim))
            ($other (TransportPending sequent-formation $claim)))))
        (none (gslt:invalid "the stage has no such judgment" (car-atom $claim)))))))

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
(= (seq:substitution (StageActions $code $lang $page $rows) $target
                     (LCons (binding $name $sort) $tail) (LCons $v $vs) $done $profile)
   (case (gslt:instantiate-scope $done $sort $profile)
     (((Ok $type)
       (case (stage:form-fields $lang $page (gslt:receipt-fields context $target)
               (LCons $type LNil) (LCons $v LNil) $profile)
         (((Found formed $_ $_1)
           (seq:substitution (StageActions $code $lang $page $rows) $target $tail $vs (LCons ($name $v) $done) $profile))
          ((Exhausted $_2) (gslt:invalid "the assignment does not preserve the sort" ($name $type $v)))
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
                       (gslt:invalid "the sequent route misses its receiving stage" $tip)))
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
           (gslt:invalid "assumptions and conclusion need one receiving stage and telescope" $point)))
      ($bad $bad))))

; Every ordinary assumption becomes one additional proof parameter.
; The proof abstraction closes over the whole caller telescope. Its
; receiving type is built again from the two lists in their given order.
(= (seq:prepare (StageProgram $stage (Presented $q $lang $page) $_) $scope $claims $goal)
   (let* (($params (gslt:receipt-fields context $scope))
          ($body (question:inputs $lang $params $claims $goal))
          ($statement (sequent $scope (gslt:tagged assumptions $claims) $goal)))
     (case (gslt:bad-in $body)
       ((none (Ok (Sequent (ScopedQuestion $lang $page $body) $statement)))
        ((some $bad) (gslt:diagnostic $bad))))))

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

; The submitted context, conclusion and complete proof are all checked.
; In particular a witness at two coincident names is not a witness at
; two arbitrary names of the same type.
(: seq:check (-> %Undefined% Atom %Undefined% %Undefined%))
(= (seq:check (Sequent $query $statement) $receipt $profile)
   (let $invalid (gslt:invalid "the proof does not establish this sequent" $statement)
     (case $receipt
       (((derivation $conclusion (by $p))
         (if (gslt:alpha-eq $statement $conclusion)
             (case (question:check $query $p $profile)
               (((Found checked $_ $_1) (Ok $statement))
                ((Exhausted $_2) $invalid)
                ((Pending $_3) (TransportPending sequent-proof $statement))
                ($bad $bad)))
             $invalid))
        ($_ $invalid)))))

(= (gslt:try-probe (sequent-at $given $claim) $probe $library $work)
   (let* (((Ok $n $reading) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $n $reading)))
     (case (seq:at $given $claim $probe $library $profile)
       (((Ok (Sequent $query $statement))
         (case (question:discover $query $profile)
           (((Found $p $_ $cost)
             (let $proof (derivation $statement (by $p))
               (case (seq:check (Sequent $query $statement) $proof $profile)
                 (((Ok $_1) (Hit (sequent-at $given $claim) $proof)) ($bad $bad)))))
            ((Exhausted $_2) none)
            ((Pending $_3) none)
            ($bad $bad))))
        ($bad $bad)))))

(= (ind:replay (sequent-at $given $claim) $probe $proof $library $profile)
   (case (seq:at $given $claim $probe $library $profile)
     (((Ok $sequent) (seq:check $sequent $proof $profile)) ($bad $bad))))

; The mapped proof must be a term over the receiving constructors.
; The caller supplies the new telescope independently of this image.
(= (seq:read (Sequent $query $statement) $receipt $profile)
   (case $receipt
     (((derivation $actual (by $p))
       (if (gslt:alpha-eq $statement $actual)
           (case (question:read $query $p $statement $profile)
             (((Ok ($_ $tree)) (Ok (ReadSequent $p $tree))) ($bad $bad)))
           (gslt:invalid "the source derivation has a different sequent" $actual)))
      ($other (gslt:invalid "a sequent needs a checked derivation" $statement)))))

(= (seq:proof-term $map $proof)
   (let $image (gslt:stage-written-term $map $proof)
     (case (gslt:bad-in $image)
       ((none (Ok $map $image))
        ((some $bad) (gslt:diagnostic $bad))))))
(= (seq:image (CompiledRoute $map $_ $_1) (ReadSequent $p $_2) $profile)
   (seq:proof-term $map $p))
(= (seq:image (TheoryMapWitnesses (MapSource $map (StageActions $_ $_1 $before $_2) $rules $_3 $_4)
               $_5 (Readings $_6) $proofs)
               (ReadSequent ($op $_7) $tree) $profile)
   (let $action (mapping:action $map $rules $proofs $before)
     (case (mapping:move $action 0 $tree $profile)
       (((Ok $new) (Ok $map ($op $new)))
        ($bad (gslt:map-result $bad))))))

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
         (((Ok $p)
           (case (gslt:route-arrow $here $hop $library)
             (((Ok $there $written)
               (case (ind:hop-action $here $there $written $library $profile)
                 (((Action $action $_ $_2)
                   (seq:advance $action $given $claim $probe $hop $tail $there
                     $p $library $profile))
                  ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

(= (seq:advance $action $given $claim $probe $hop $tail $there $proof $library $profile)
   (let* (($points (gslt:receipt-fields assumptions $given))
          (($tag $visits) (decons-atom $probe))
          ($next (gslt:prepend-field visits (map-atom $visits $v (seq:continue $there $hop $v)))))
     (case (seq:image $action $proof $profile)
       (((Ok $map $value)
         (case (seq:push-points $map (LCons $claim $points) $profile)
           (((Ok (LCons $goal $images))
             (let $assumptions (gslt:tagged assumptions $images)
               (case (seq:at $assumptions $goal $next $library $profile)
                 (((Ok (Sequent $query $statement))
                   (let $result (derivation $statement (by $value))
                     (case (seq:check (Sequent $query $statement) $result $profile)
                       (((Ok $_) (seq:carry-proof (sequent-at $assumptions $goal)
                                  $there $next $tail $result $library $profile))
                        ($bad $bad)))))
                  ($bad $bad)))))
            ($bad $bad))))
        ($bad $bad)))))
