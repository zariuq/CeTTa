; The checker of a page's proofs, computed from the page.
;
; An inference NAME becomes an operation proof:NAME into a new sort of
; proofs. Each judgment takes a proof as its first argument, and the
; conclusion of NAME has the proof that NAME builds. When the proof is the
; one input of every judgment, the inferences of the page check proofs:
; the outermost operation selects the inference, and its arguments are the
; proofs of the premises.
;
; A block "fresh x:A in {J}" is proved by a function of x, and a block
; "with H in {J}" by a function of the proof of H. A proof therefore binds
; what the derivation binds.
;
; The operation takes one proof for each judgment among the premises, and
; those unknowns that a checker cannot find. It reads the premises in
; order, and each answer determines unknowns. An unknown that a binder or a
; hypothesis needs before that, or that no answer determines, is recorded.
;
; Equations and apartness are tests. They follow the premises that ask, so
; that every answer is known when a test comes.
;
; Sort parameters are resolved first. They are then unknowns like others.

; ---- what an answer determines ----

; Whether an answer to the premises gives the value before it is needed.
(= (gslt:answered $name LNil) False)
(= (gslt:answered $name (LCons $premise $rest))
   (case $premise
     (((judgment $head $arguments)
       (if (gslt:member $name (gslt:collect-fields gslt:determined-names $arguments)) True
           (gslt:answered $name $rest)))
      ((opening $hint $type $body)
       (if (gslt:member $name (gslt:sort-names-in $type)) False
           (gslt:answered $name (gslt:append $body $rest))))
      ((assuming (judgment $head $arguments) $body)
       (if (gslt:member $name (gslt:collect-fields gslt:names $arguments)) False
           (gslt:answered $name (gslt:append $body $rest)))))))

; The part of the telescope that the proof records, read from the end. An
; argument brings the unknowns that its sort mentions.
(= (gslt:recorded-part $asked LNil $mentioned $part) $part)
(= (gslt:recorded-part $asked (LCons ($name $type) $earlier) $mentioned $part)
   (if (if (gslt:member $name $mentioned) True (not (gslt:answered $name $asked)))
       (gslt:recorded-part $asked $earlier
         (gslt:append (gslt:sort-names-in $type) $mentioned) (LCons ($name $type) $part))
       (gslt:recorded-part $asked $earlier $mentioned $part)))

; ---- the premises with their proofs ----

(= (gslt:select-premises $kind LNil) LNil)
(= (gslt:select-premises $kind (LCons $premise $rest))
   (let $others (gslt:select-premises $kind $rest)
     (case $premise
       (((opening $hint $type $body)
         (let $inside (gslt:select-premises $kind $body)
           (if (== $inside LNil) $others (LCons (opening $hint $type $inside) $others))))
        ((assuming $fact $body)
         (let $inside (gslt:select-premises $kind $body)
           (if (== $inside LNil) $others (LCons (assuming $fact $inside) $others))))
        ((judgment $head $arguments) (if (== $kind asked) (LCons $premise $others) $others))
        ($test (if (== $kind tested) (LCons $premise $others) $others))))))

(= (gslt:numbered-name $stem $n $taken)
   (let $name (format-args "{}{}" ($stem $n))
     (if (gslt:member $name $taken) (gslt:numbered-name $stem (+ $n 1) $taken) $name)))
(= (gslt:function-type LNil $type) $type)
; Discard a binder from a result type only if that type is already
; closed over the remaining telescope. Otherwise a product keeps both
; the immediately bound variable and all earlier indices in place.
(= (gslt:function-type (LCons $domain $scope) $type)
   (let $body (if (gslt:same (gslt:lift-type 0 1 $type) $type)
                   (tarrow $domain $type)
                   (tpi (gslt:format "u{}" (gslt:length $scope)) $domain $type))
     (gslt:function-type $scope $body)))
; The proof of a hypothesis is bound around its block. (Around SORT SCOPE AT)
; holds the sort of proofs, the sorts of the binders around, innermost first,
; and the place of each variable of the page among them.
(= (gslt:prove-premises $around $context LNil) (Proved LNil $context))
(= (gslt:prove-premises $around $context (LCons $premise $rest))
   (let* (((Proved $first $next) (gslt:prove-premise $around $context $premise))
          ((Proved $others $last) (gslt:prove-premises $around $next $rest)))
     (Proved (LCons $first $others) $last)))
(= (gslt:prove-premise (Around $sort $scope $at) $context $premise)
   (let $moved (gslt:edit-patterns (ShiftIndices 1) 0 $at)
     (case $premise
       (((judgment $head $arguments)
         (let $name (gslt:numbered-name "proof" 1 (gslt:context-names $context))
           (Proved (judgment $head (LCons (gslt:at-binders $name (gslt:length $scope))
                                          (gslt:edit-patterns (SubstituteScope $at) 0 $arguments)))
                   (LCons ($name (gslt:function-type $scope $sort)) $context))))
        ((opening $hint $type $body)
         (let* (($domain (gslt:instantiate-type $type $at))
                ((Proved $inside $next)
                 (gslt:prove-premises (Around $sort (LCons $domain $scope) (LCons (bvar 0) $moved)) $context $body)))
           (Proved (opening $hint $domain $inside) $next)))
        ((assuming (judgment $head $arguments) $body)
         (let (Proved $inside $next)
              (gslt:prove-premises (Around $sort (LCons $sort $scope) $moved) $context $body)
           (Proved (opening "h" $sort
                     (LCons (assuming (judgment $head (LCons (bvar 0)
                                        (gslt:edit-patterns (SubstituteScope $moved) 0 $arguments)))
                              $inside) LNil))
                   $next)))
        ((RuleTest $form) (Proved (RuleTest $form) $context))
        ($test (Proved (gslt:edit-judgment-premise (SubstituteScope $at) $test) $context))))))

; ---- the page ----

; Side conditions of structural steps retain their undecorated input
; positions. proof:include-tests closes their dependencies.
(= (gslt:prove-items $sort $items) (proof:items none $sort $items))
(= (proof:items $sites $sort LNil) LNil)
(= (proof:items $sites $sort (LCons $item $rest))
   (let $others (proof:items $sites $sort $rest)
     (if (condition:is-own $item) (LCons $item $others) (proof:item $sites $sort $item $others))))

; A separate observation of a rule instance retains the entire source
; telescope. In particular two middles of a transitive inference can
; yield the same conclusion. Each premise consumes its instance locally.
; No assignment is copied into the proof passed to the ordinary checker.
(= (proof:port $hint $sort (PortTelescope $names $types))
   (PortTelescope (if (== $names LNil) LNil (LCons (gslt:unused-binder-name $hint $names) $names))
                  (LCons (if (== $names LNil) (tbase $sort) $sort) $types)))
(= (proof:sites $sort $scope $context LNil) (Proved LNil $context))
(= (proof:sites $sort $scope $context (LCons $p $ps))
   (let* (((Proved $first $next) (proof:site $sort $scope $context $p))
          ((Proved $tail $last) (proof:sites $sort $scope $next $ps)))
     (Proved (LCons $first $tail) $last)))
(= (proof:site $sort $scope $context $premise)
   (case $premise
     (((judgment $j (LCons $proof $args))
       (let* (($id (gslt:numbered-name "site" 1 (gslt:context-names $context)))
              ($value (gslt:at-binders $id (gslt:length $scope))))
         (Proved (judgment $j (LCons $proof (LCons $value $args)))
                 (LCons ($id (gslt:function-type $scope $sort)) $context))))
      ((opening $hint $type $ps)
       (let (Proved $body $end) (proof:sites $sort (LCons $type $scope) $context $ps)
         (Proved (opening $hint $type $body) $end)))
      ((assuming (judgment $j (LCons $local $args)) $ps)
       (let (Proved $body $end) (proof:sites $sort $scope $context $ps)
         (Proved (assuming (judgment $j (LCons $local (LCons $local $args))) $body) $end)))
      ($test (Proved $test $context)))))

(= (proof:item $sites $sort (item $origin $label $body) $others)
     (case $body
       (((djudgment $name $ports $inputs $observation)
         (LCons
           (if (== $observation ordinary)
               (let* (($extra (case $sites (((some $prefix) True) ($other False))))
                      ($all (if $extra (proof:port "site" $sort $ports) $ports))
                      ($count (+ $inputs (if $extra 2 1))))
                 (item $origin $label (djudgment $name (proof:port "proof" $sort $all) $count ordinary)))
               (gslt:bad "a computed judgment has no inferences to prove it" $name))
           $others))
        ((dinference $name $context $premises (judgment $head $arguments))
         (let* (($asked (gslt:select-premises asked $premises))
                ($ordered (gslt:append $asked (gslt:select-premises tested $premises)))
                ((Proved $proved $reversed)
                  (gslt:prove-premises (Around (tbase $sort) LNil LNil) (gslt:reverse $context) $ordered))
                ($part (if (== $sites guide) LNil (gslt:recorded-part $asked $reversed LNil LNil)))
                ($operation (format-args "proof:{}" ($name)))
                ($proof (apply $operation (gslt:conversion-variables $part)))
                ((origin $instance $_ $_2) $origin)
                ($terms (gslt:new-item $instance term $operation (gslt:proof-operation $operation $sort $part))))
           (LCons $terms
             (case $sites
               (((some (Sites $prefix $depth))
                 (let* (($op (str:concat $prefix $name))
                        ((Proved $annotated $all) (proof:sites (tbase $sort) LNil $reversed $proved))
                        ($slots (if (== $depth tree)
                            (let $n (- (gslt:length $all) (gslt:length $reversed))
                              (gslt:append $context (gslt:reverse (gslt:take $n $all))))
                            $context))
                        ($key (apply $op (gslt:conversion-variables $slots)))
                        ($extra (gslt:new-item $instance term $op (gslt:proof-operation $op $sort $slots)))
                        ($goal (judgment $head (LCons $proof (LCons $key $arguments)))))
                   (LCons $extra
                     (LCons (item $origin $label (dinference $name (gslt:reverse $all) $annotated $goal))
                       $others))))
                ($mode
                 (LCons (item $origin $label (dinference $name (gslt:reverse $reversed) $proved
                                               (judgment $head (LCons $proof $arguments)))) $others)))))))
        ($other (LCons (item $origin $label $other) $others)))))

; The proof operations of an indexed conversion are the same inferences
; that execution uses. Keep both diagonal premises and the actual index.
; Distinct readings of an overloaded equation need distinct proofs.
(= (proof:ordinary LNil) LNil)
(= (proof:ordinary (LCons (equation $name $_ $_1 $_2 $_3 $_4) $rest))
   (LCons $name (proof:ordinary $rest)))
(= (proof:retain $ordinary LNil) LNil)
(= (proof:retain $ordinary (LCons (item $o $label $body) $items))
   (let $tail (proof:retain $ordinary $items)
     (case $body
       (((dformation $sort $j)
         (LCons (item $o (lbl conversion-sort $sort) (dformation $sort $j)) $tail))
        ((dequation (equation $n $_2 $_3 $_4 $_5 $_6))
         (if (gslt:member $n $ordinary) (LCons (item $o $label $body) $tail) $tail))
        ($other (LCons (item $o $label $body) $tail))))))
(= (proof:formed $taken LNil) LNil)
(= (proof:formed $taken (LCons (item $origin $_ (dinference $name $ctx $ps $goal)) $more))
   (let* (($id (gslt:unused-binder-name $name $taken))
          ($law (gslt:new-item $origin inference $id (dinference $id $ctx $ps $goal))))
     (LCons $law (proof:formed (LCons $id $taken) $more))))
(= (proof:source (gvalue $items $exports $origins $collections $bare))
   (let $page (gvalue $items $exports $origins $collections $bare)
     (if (== (gslt:items-of-kind formation $items) LNil) (Ok $page)
         (case (gslt:transform-presentation "evidence" $page ())
           (((Presentation $lang (gvalue $all $ex $os $cs $nt))
             (case (gslt:check-declarations $lang $all LNil)
               (((CheckedJudgments (language $_ $_1 $_2 $equations $_3) $_4 $_5 $_6 $laws $_7 $_8 $_9 $_10)
                 (let* (($kept (proof:retain (proof:ordinary $equations) $all))
                        ($extra (proof:formed (gslt:transform-rule-names $kept) $laws)))
                   (Ok (gvalue (gslt:append $kept $extra) $ex $os $cs $nt))))
                ($bad $bad))))
            ($bad $bad))))))

(= (gslt:with-proofs $page) (proof:page $page check-proof))
(= (proof:page $page $direction)
   (case (proof:source $page) (((Ok $plain) (proof:decorate $direction $plain)) ($other $other))))
(= (proof:decorate $direction (gvalue $items $exports $origins $collections $bare))
   (let* (($taken (gslt:append (gslt:sort-names (gslt:items-of-kind sort $items))
                               (scheme:op-labels (gslt:term-rules (gslt:items-of-kind term $items)))))
          ($sort (gslt:unused-binder-name "Proof" $taken))
          ($sites (case $direction
             ((record-instance (some (Sites (hyp:prefix "site:" (gslt:append $taken (hyp:labels $items))) root)))
              (check-tree (some (Sites (hyp:prefix "site:" (gslt:append $taken (hyp:labels $items))) tree)))
              (record-guide guide)
              ($ordinary none))))
          ($decorated (proof:items $sites $sort $items))
          ($proved (case (gslt:bad-in $decorated)
                     ((none (proof:include-tests $items $decorated))
                      ((some $issue) (LCons $issue LNil))))))
     (case (gslt:bad-in $proved)
       (((some $error) $error)
        (none
         (case (gslt:check-items (LCons (gslt:new-item proofs sort $sort (dsort $sort none)) $proved))
           (((Ok $checked) (Ok (gvalue $checked $exports $origins $collections $bare)))
            ($invalid $invalid))))))))

; ---- the program ----

; Both directions use exactly the same proof constructors and telescopes.
; In the checker the proof (position 0) is the only input. In the recorder
; the original inputs, shifted by one, stay inputs. The proof is the first
; output, before the original outputs. Tests never acquire a proof field.
(= (gslt:proof-inputs $direction LNil) LNil)
(= (gslt:proof-inputs $direction (LCons (djudgment $j $_ $n $_1) $more))
   (let $tail (gslt:proof-inputs $direction $more)
     (if (proof:test-name $j) $tail
       (let $ports (case $direction
              ((check-proof (0))
               (check-tree (0))
               (record-proof (gslt:list-to-tuple (gslt:range-from 1 $n)))
               (record-guide (gslt:list-to-tuple (gslt:range-from 1 $n)))
               (record-instance (gslt:list-to-tuple (gslt:range-from 2 $n)))))
         (LCons ($j $ports) $tail)))))

(= (gslt:transform-proof-page $name $value $direction)
   (case (gslt:transform-presentation $name $value ())
     (((Presentation $language (gvalue $items $exports $origins $collections $bare))
       (gslt:transform-theory-observing $language (gvalue $items $exports $origins $collections $bare)
         (gslt:proof-inputs $direction (gslt:items-of-kind judgment $items))))
      ($refused $refused))))

(= (gslt:transform-with-proofs $name $value $direction)
   (case (scheme:elaborate $value)
     (((Ok $page $_)
       (case (proof:page $page $direction)
         (((Ok $checker) (gslt:transform-proof-page $name $checker $direction))
          ($bad (gslt:diagnostic $bad)))))
      ($bad (gslt:diagnostic $bad)))))

; Check the authored judgments before changing their ports. Requiring
; successful proof discovery here would reject even an explicitly given
; equality witness whenever unassisted conversion was unavailable.
(= (gslt:compile-proof-page $direction $prepare $path $theory $library)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $lang (gvalue $items $_ $_1 $_2 $_3))
           (case (gslt:check-declarations $lang $items LNil)
             (((CheckedJudgments $reading $forms $ports $clauses $laws $ordinary $sig $families $numeric)
               (case ($prepare $value)
                 (((Ok $page) (gslt:transform-with-proofs $name $page $direction))
                  ($bad (gslt:diagnostic $bad)))))
              ($failure $failure))))
          ($refused $refused))))
      ($refused $refused))))

(= (gslt:compile-with-proofs $path $theory $library)
   (gslt:compile-proof-page check-proof Ok $path $theory $library))

(= (gslt:compile-recording $path $theory $library)
   (gslt:compile-proof-page record-proof Ok $path $theory $library))


; In this observation the first two outputs are the ordinary proof
; and the top rule with the values of its source parameters.
(= (gslt:compile-instances $path $theory $library)
   (gslt:compile-proof-page record-instance Ok $path $theory $library))


; A receiver can recover the full tree of instantiated parameters
; from an ordinary proof. Every conclusion and every premise has to
; check before the corresponding site is returned. The second field is
; an output of the checker, never evidence supplied by its caller.
(= (gslt:compile-readback $path $theory $library)
   (gslt:compile-proof-page check-tree Ok $path $theory $library))
