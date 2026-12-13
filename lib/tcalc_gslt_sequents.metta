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
               (Ok $stage (cons-atom context (gslt:list-to-tuple $bindings)) (Into $target $images) $claim))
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
              ((some $old) (and (== $old (Pair $scope $images)) (seq:points $rest $seen)))))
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
         (((Ok $visits) (Ok (cons-atom visits (gslt:list-to-tuple $visits))))
          ($bad $bad))))
      ($bad $bad))))

; Check the full declaration before taking each arrow. Otherwise a
; noninjective sort map could make an ill-formed input appear valid.
(= (seq:form (StageProgram $stage $source $program) $scope $claim $profile)
   (let $world (StageProgram $stage $source $program)
     (case (gslt:index-of (repr (car-atom $claim)) (ind:judgments $world) 0)
       (((some $mode)
         (case (gslt:run-stage-goal $program (form-sequent $scope $claim) $profile)
           ((((formed-judgment $full)) (Ok (StagePoint $world (ScopedClaim $scope $mode) $full)))
            (((queried $head refused)) (gslt:refused "the judgment is not formed in this telescope" $claim))
            ($other (TransportPending sequent-formation $claim)))))
        (none (gslt:refused "the stage has no such judgment" (car-atom $claim)))))))

(= (seq:carry $map LNil) LNil)
(= (seq:carry $map (LCons (binding $name $sort) $tail))
   (LCons (binding $name (gslt:stage-sort $map $sort)) (seq:carry $map $tail)))

(= (gslt:probe-image $map $judgments (ScopedClaim $scope $mode) $claim
                    (StageProgram $stage (Presented $q $lang $named) $text) $profile)
   (let* ((($head $args) (decons-atom $claim))
          ($mapped (seq:carry $map (gslt:receipt-fields context $scope))))
     (case (gslt:claim-image $map $judgments $mode (repr $head) (gslt:tuple-list $args) $named 0 $profile)
       (((Ok $name $value) (seq:form (StageProgram $stage (Presented $q $lang $named) $text)
           (cons-atom context (gslt:list-to-tuple $mapped)) $value $profile))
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
                   (if (== $tip $end)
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
       (if (== ($world $frame) ($target $scope))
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
          ($entry (cons-atom (parse $name) $args)))
     (Families (format-args "(family {} {})\n{}" ($name (repr $head) $suffix))
       (LCons (given $entry) $context))))

(= (seq:prepare (StageProgram $stage (Presented $q $lang (gvalue $items $exports $origins $collections $bare)) $text)
                $scope $claims $goal)
   (let* (((JudgmentPresentation $modes $rules $families) (gslt:judgment-presentation $items))
          ($used (gslt:append $families
                  (gslt:append (gslt:transform-rule-names $items)
                    (gslt:judgment-names (gslt:declaration-bodies $modes)))))
          ((Families $extra $entries) (seq:families (gslt:unused-rule-prefix "Given" $used) 0 $claims))
          ($bindings (gslt:receipt-fields context $scope))
          ($context (cons-atom context (gslt:list-to-tuple (gslt:append $bindings $entries)))))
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

(: seq:check (-> %Undefined% Atom %Undefined% %Undefined%))
(= (seq:check (Sequent $program $context $goal) $proof $profile)
   (case (gslt:run-stage-goal $program (read-sequent $context $proof (conclusion $goal)) $profile)
     ((((sequent-proof checked $root)) (Ok $root))
      (((sequent-proof invalid)) (gslt:refused "the proof does not establish this sequent" $goal))
      ($other (TransportPending sequent-proof $goal)))))

(= (gslt:try-probe (sequent-at $given $claim) $probe $library $work)
   (let* (((Ok $n $reading) (gslt:stage-work $work))
          ($profile (gslt:stage-profile $n $reading)))
     (case (seq:at $given $claim $probe $library $profile)
       (((Ok (Sequent $program $context $goal))
         (let $trace (gslt:run-stage-goal $program (derive-sequent $context $goal) $profile)
           (case (gslt:find-derivation (gslt:tuple-list $trace))
             (((some $proof)
               (case (seq:check (Sequent $program $context $goal) $proof $profile)
                 (((Ok $_) (Hit (sequent-at $given $claim) $proof)) ($bad $bad))))
              (none none)))))
        ($bad $bad)))))

(= (ind:replay (sequent-at $given $claim) $probe $proof $library $profile)
   (case (seq:at $given $claim $probe $library $profile)
     (((Ok $sequent) (seq:check $sequent $proof $profile)) ($bad $bad))))
