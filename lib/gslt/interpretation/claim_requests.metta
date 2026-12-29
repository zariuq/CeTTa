; A stage point contains the entire sequent, in declaration order.
; Select inputs only after checking the dependent telescope. Search
; may change the observation or offer terms. The receiver uses its
; own original declaration and takes the submitted proof as input.

(= (stage:declaration $name (gvalue $items $_ $_1 $_2 $_3) $choices)
   (let* (($ds (gslt:items-of-kind judgment $items))
          ($in (gslt:read-projections (gslt:tuple-list $choices) (gslt:judgment-names $ds) LNil)))
     (case (gslt:bad-in $in)
       ((none (gslt:judgment-ports $name (gslt:read-judgment-ports $in $ds)))
        ((some $problem) $problem)))))

; A caller context is a telescope, not an unordered supply of constants.
; Check the domain against the preceding slots before extending lookup.
(= (stage:columns $g LNil LNil) "(@ (answer formed))")
(= (stage:columns $g (LCons $s $ss) (LCons $v $vs))
   (gslt:format "(@ (kind (e. {}) (e. {}) (@ (well (e. {}) (e. {}) (e. {}) {}))))"
     (repr $g) (repr $s) (repr $g) (repr $s) (repr $v) (stage:columns $g $ss $vs)))
(= (stage:column-scope $g LNil $types $fields)
   (stage:columns $g $types $fields))
(= (stage:column-scope $g (LCons (binding $x $s) $rest) $types $fields)
   (gslt:format "(@ (kind (e. {}) (e. {}) {}))" (repr $g) (repr $s)
       (stage:column-scope (variable $s $x $g) $rest $types $fields)))
(= (stage:form-fields $lang (gvalue $items $_ $_1 $_2 $_3) $scope $types $fields $profile)
   (let* (($tests (stage:column-scope empty $scope $types $fields))
          ($rules (gslt:step-lines "column." (formation:clauses $lang $items) LNil))
          ($text (gslt:format "{}{}(check-columns)\n(transform columns (take (check-columns)) (make (* {})))\n"
                  (formation:preamble $lang) (gslt:inference-text $rules) $tests)))
     (stage:answer $text $profile)))
(= (stage:form-columns $lang $page $scope $telescope $fields $profile)
   (case (gslt:table-shape $telescope $fields $profile)
     (((Ok $types) (stage:form-fields $lang $page $scope (gslt:receipt-fields sorts $types) $fields $profile))
      ($issue $issue))))
(= (stage:form-claim $lang $page $claim $profile)
   (stage:form-at $lang $page LNil $claim $profile))
(= (stage:form-at $lang $page $scope $claim $profile)
   (let* (($head (gslt:claim-name $claim))
          ($fields (gslt:tuple-list (cdr-atom $claim))))
     (case (stage:declaration $head $page ())
       (((some (JudgmentPorts $_ $telescope $in $out $_1))
         (if (== (gslt:length $fields) (gslt:length (gslt:port-types $telescope)))
             (stage:form-columns $lang $page $scope $telescope $fields $profile)
             (Exhausted 0)))
        (none (Exhausted 0))
        ($issue $issue)))))

(= (stage:field $v) (token (repr $v)))
(= (stage:arguments LNil) LNil)
(= (stage:arguments (LCons $value $rest))
   (LCons (stage:field $value) (stage:arguments $rest)))
(= (stage:proof-request $claim $page $choices $direction $proof)
   (let* (($head (gslt:claim-name $claim))
          ($args (stage:arguments (gslt:tuple-list (cdr-atom $claim))))
          ((some (JudgmentPorts $_ $tel $in $out $_1)) (stage:declaration $head $page $choices))
          ($fields (if (== $direction record-proof)
                       (gslt:append (gslt:select-ports $in $args) (LCons (token "$evidence") (gslt:select-ports $out $args)))
                       (LCons (stage:field $proof) $args)))
          ($call (gslt:step-call (gslt:premise-call (form (LCons (token $head) $fields)))))
          ($return (if (== $direction record-proof) "$evidence" "checked")))
     (gslt:format "(goal {} (@ (answer {})))" (gslt:transform-text $call) $return)))

(= (stage:projection (language $name $_ $_1 $_2 $_3) $page $direction $choices $rank)
   (let $projected (gslt:proof-projection $name $page $direction $choices $rank)
     (case $projected
       (((Compiled $n $m $text)
         (if (and (== $direction record-proof) (== $rank none))
             (gslt:specific-first $projected)
             $projected))
        ($other $other)))))
; A proof uses the same external relations on discovery and replay.
; A row is persistent during the search. Consume the supplied rows
; only at the answer so the native observer sees a singleton result.
(= (stage:proof-program $program $environment $question $ranked)
   (let* (((Providers $rows $providers) (case $environment
              (((Providers $_ $_2) $environment) ($plain (Providers $plain LNil)))))
          ($prefix (image:unused $program "observe.proof."))
          ($endpoint (str:concat $prefix "result"))
          ($query (if (== $rows "") $question
                      (image:replace $question "(@ (answer " (gslt:format "(@ ({} " $endpoint))))
          ($done (if (== $rows "") $providers
                     (LCons ("answer" (gslt:format "(take ({} $v) {}) (make (answer $v))" $endpoint $rows))
                            $providers)))
          ($all (if $ranked
                    (LCons ("pending" (gslt:format "(take (pending) {}) (make (answer (pending)))" $rows)) $done)
                    $done))
          ($actions (gslt:step-lines $prefix $all LNil)))
     (gslt:format "{}\n{}\n{}\n{}\n" $program (gslt:inference-text $actions) $rows $query)))

(= (stage:ask $lang $page $environment $claim $choices $direction $proof $rank)
   (case (stage:projection $lang $page $direction $choices $rank)
     (((Compiled $_ $_1 $program)
       (let $goal (stage:proof-request $claim $page $choices $direction $proof)
         (Ok (stage:proof-program $program $environment $goal (not (== $rank none))))))
      ($bad $bad))))

(= (stage:discover $lang $page $environment $claim $choices $profile)
   (case (stage:ask $lang $page $environment $claim $choices record-proof none none)
     (((Ok $text) (stage:discover-in $text $claim $profile))
      ($issue $issue))))
(= (stage:discover-in $text $claim $profile)
   (case (stage:find-answer $text $profile)
     (((Found $proof $_ $work) (some (derivation (conclusion $claim) (by $proof))))
      ((Pending $_) none)
      ((Exhausted $_) none)
      ($other $other))))

(= (stage:verify $lang $page $environment $claim $proof $profile $direction)
   (case (stage:ask $lang $page $environment $claim () $direction $proof none)
     (((Ok $text)
       (case (stage:answer $text $profile)
         (((Found checked $_ $w) (Ok (gslt:claim-application (gslt:claim-name $claim)
                                        ((gslt:prepend-field arguments (cdr-atom $claim)) (context)))))
          ((Exhausted $w) (gslt:invalid "the derivation does not establish this judgment" $claim))
          ($pending (TransportPending judgment-proof $claim)))))
      ($issue $issue))))
(= (stage:check-derivation $lang $page $claim $receipt $profile)
   (stage:check-in $lang $page "" $claim $receipt $profile))
; The same predicate can be quoted at a host that binds its bare
; name. Compare the label as data and each argument in its own scope.
(= (stage:head-label $name)
   (or (== (get-metatype $name) Symbol) (== (get-type $name) String)))
(= (stage:same-claim $left $right)
   (if (and (== (get-metatype $left) Expression) (== (get-metatype $right) Expression))
       (if (and (> (size-atom $left) 0) (> (size-atom $right) 0))
           (if (and (stage:head-label (car-atom $left)) (stage:head-label (car-atom $right)))
               (and (== (gslt:claim-name $left) (gslt:claim-name $right))
                    (gslt:alpha-eq (gslt:prepend-field fields (cdr-atom $left))
                                   (gslt:prepend-field fields (cdr-atom $right))))
               False)
           False)
       False))
(= (stage:check-in $lang $page $environment $claim $receipt $profile)
   (let $invalid (gslt:invalid "the derivation does not establish this judgment" $claim)
     (case $receipt
       (((derivation (conclusion $actual) (by $proof))
         (if (and (gslt:closed-data $proof) (stage:same-claim $actual $claim))
             (case (stage:verify $lang $page $environment $claim $proof $profile check-proof)
               (((TransportPending $_ $_1) (stage:verify $lang $page $environment $claim $proof $profile check-statement))
                ($answer $answer)))
             $invalid))
        ($other $invalid)))))

; Suggestions constrain an existing operand request. The scope and type
; checks come from its telescope, and replay stays supply independent.
(= (stage:with-inputs $lang $page $environment $claim $values $profile)
   (case (stage:projection $lang $page record-proof () none)
     (((Compiled $n $m $text)
       (let* (($program (Compiled $n $m $text))
              ((Compiled $_ $_1 $body) (operand:with-values $lang $page LNil (Values $values) $program))
              ($query (stage:proof-request $claim $page () record-proof none)))
         (stage:discover-in (stage:proof-program $body $environment $query False) $claim $profile)))
      ($issue $issue))))

; A judgment belongs to the guest language. The public notation (j ...)
; works when j is a free symbol in the host. A declared operation or a
; matching MeTTa equation would instead run the question as code. In
; that case ("j" ...) denotes the very same Transform call. Resolving
; &self here as a symbol checks the caller's equations. The literal
; &self in an imported HE file would see the library alone.
(= (gslt:claim-application $name $fields)
   (case (collapse (str:string->symbol $name))
     ((($head)
       (if (and (== (get-metatype $head) Symbol)
                (== (collapse (get-type $head)) (%Undefined%)))
           (let $form (cons-atom $head $fields)
             (let $caller (str:string->symbol "&self")
               (if (== (collapse (match $caller (= $form $body) True)) ())
                   $form (cons-atom $name $fields))))
           (cons-atom $name $fields)))
      ($_ (cons-atom $name $fields)))))

(= (gslt:judgment-label $head)
   (if (== (get-type $head) String) $head (repr $head)))

(= (gslt:claim-name $claim) (gslt:judgment-label (car-atom $claim)))

; Formation and pinned proof checking both fix the mode. Read its
; resulting ports as data, even when the answer has a different arity.
(: gslt:claim-result (-> %Undefined% Atom %Undefined%))
(= (gslt:claim-result $claim $full)
   (gslt:claim-application (gslt:claim-name $claim) (cdr-atom $full)))

(= (gslt:probe-declarations (gvalue $items $exports $origins $collections $bare))
   (gslt:declaration-bodies (gslt:declarations-of-kind judgment $items)))
