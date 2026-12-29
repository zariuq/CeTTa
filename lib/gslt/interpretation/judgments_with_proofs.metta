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

; A value of the term gives the value of an unknown that stands outside the
; arguments of other unknowns and is applied to distinct bound variables, if
; at all. A member of a vector has a place, a member of a bag has none.
(= (gslt:determined-names $term)
   (case $term
     (((fvar $x) (LCons $x LNil))
      ((apply invoke (LCons (fvar $x) $spine))
       (case (gslt:bound-spine $spine)
         (((some $indices) (if (== (gslt:dedup $indices) $indices) (LCons $x LNil) LNil))
          (none LNil))))
      ((apply invoke $fields) LNil)
      ((apply $label $fields) (gslt:collect-fields gslt:determined-names $fields))
      ((lambda $hint $body) (gslt:determined-names $body))
      ((mlambda $count $hints $body) (gslt:determined-names $body))
      ((coll vec $members $tail)
       (gslt:append (gslt:option-list $tail) (gslt:collect-fields gslt:determined-names $members)))
      ($other LNil))))

(= (gslt:sort-names-in $type) (gslt:names (scheme:image-code none $type)))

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
(= (gslt:function-type (LCons $domain $scope) $type)
   (gslt:function-type $scope (tarrow $domain $type)))
(= (gslt:at-binders $name $depth)
   (if (== $depth 0) (fvar $name)
       (apply invoke (LCons (fvar $name) (gslt:reverse (gslt:capture-spine $depth $depth))))))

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
         (if (gslt:same (gslt:lift-type 0 1 $type) $type)
             (let (Proved $inside $next)
                  (gslt:prove-premises (Around $sort (LCons $type $scope) (LCons (bvar 0) $moved)) $context $body)
               (Proved (opening $hint $type $inside) $next))
             (Proved (gslt:bad "the sort of a fresh variable depends on another one" $hint) $context)))
        ((assuming (judgment $head $arguments) $body)
         (let (Proved $inside $next)
              (gslt:prove-premises (Around $sort (LCons $sort $scope) $moved) $context $body)
           (Proved (opening "h" $sort
                     (LCons (assuming (judgment $head (LCons (bvar 0)
                                        (gslt:edit-patterns (SubstituteScope $moved) 0 $arguments)))
                              $inside) LNil))
                   $next)))
        ($test (Proved (gslt:edit-judgment-premise (SubstituteScope $at) $test) $context))))))

; ---- the page ----

; A condition of an equation or a rewrite can be a test. An answer has a
; proof, and there is no place for one. Two terms are compared by a judgment
; that takes no proof (condition:is-test).
(= (gslt:asks-judgment LNil) False)
(= (gslt:asks-judgment (LCons $condition $rest))
   (case $condition
     (((query $head $arguments) (if (condition:is-test $head) (gslt:asks-judgment $rest) True))
      ((judgment $head $arguments) True)
      ((opening $hint $type $body) (gslt:asks-judgment (gslt:append $body $rest)))
      ((assuming $fact $body) True)
      ($test (gslt:asks-judgment $rest)))))
(= (gslt:tested-conditions $item $conditions $label)
   (if (gslt:asks-judgment $conditions) (gslt:bad "a condition has no place for the proof of a judgment" $label) $item))

(= (gslt:telescope-codes LNil) LNil)
(= (gslt:telescope-codes (LCons ($name $type) $rest))
   (LCons (gslt:pattern-sort (scheme:image-code none $type)) (gslt:telescope-codes $rest)))
(= (gslt:proof-operation $label $sort $part)
   (let* (($names (gslt:context-names $part))
          ($codes (gslt:telescope-codes $part))
          ($plain (== (gslt:collect-fields gslt:sort-names-in (scheme:values $part)) LNil)))
     (dterm (grule $label $sort (gslt:indexed-params $names $codes)
              (if $plain none (indexed $names $codes $sort)) bare))))

(= (gslt:prove-items $sort LNil) LNil)
(= (gslt:prove-items $sort (LCons $item $rest))
   (let $others (gslt:prove-items $sort $rest)
     (if (condition:is-own $item) (LCons $item $others) (gslt:prove-item $sort $item $others))))
(= (gslt:prove-item $sort (item $origin $label $body) $others)
     (case $body
       (((djudgment $name (PortTelescope $names $types) $inputs $observation)
         (LCons
           (if (== $observation ordinary)
               (item $origin $label (djudgment $name
                 (PortTelescope (if (== $names LNil) LNil (LCons (gslt:unused-binder-name "proof" $names) $names))
                                (LCons (if (== $names LNil) (tbase $sort) $sort) $types))
                 (+ $inputs 1) ordinary))
               (gslt:bad "a computed judgment has no inferences to prove it" $name))
           $others))
        ((dinference $name $context $premises (judgment $head $arguments))
         (let* (($asked (gslt:select-premises asked $premises))
                ($ordered (gslt:append $asked (gslt:select-premises tested $premises)))
                ((Proved $proved $reversed)
                  (gslt:prove-premises (Around (tbase $sort) LNil LNil) (gslt:reverse $context) $ordered))
                ($part (gslt:recorded-part $asked $reversed LNil LNil))
                ($operation (format-args "proof:{}" ($name)))
                ($proof (apply $operation (gslt:conversion-variables $part)))
                ((origin $instance $_ $_2) $origin))
           (LCons (gslt:new-item $instance term $operation (gslt:proof-operation $operation $sort $part))
             (LCons (item $origin $label (dinference $name (gslt:reverse $reversed) $proved
                                           (judgment $head (LCons $proof $arguments))))
               $others))))
        ((dequation (equation $name $context $conditions $l $r $given))
         (LCons (gslt:tested-conditions (item $origin $label $body) $conditions $label) $others))
        ((drewrite (rewrite $name $context $conditions $l $r $given))
         (LCons (gslt:tested-conditions (item $origin $label $body) $conditions $label) $others))
        ((dformation $_3 $_4) $others)
        ($other (LCons (item $origin $label $other) $others)))))

; A formation judgment says for which terms the equations hold.
; Evidence for a positive inference cannot justify absence. Introducing
; a proof input before checking this would change the negative question
; from "are there no answers?" to "does this proof give no answer?".
(= (gslt:formed-terms-equated $items)
   (if (== (gslt:items-of-kind equation $items) LNil) LNil (gslt:items-of-kind formation $items)))

(= (gslt:with-proofs (gvalue $items $exports $origins $collections $bare))
   (let* (($taken (gslt:append (gslt:sort-names (gslt:items-of-kind sort $items))
                               (scheme:op-labels (gslt:term-rules (gslt:items-of-kind term $items)))))
          ($sort (gslt:unused-binder-name "Proof" $taken))
          ($formed (gslt:formed-terms-equated $items))
          ($proved (if (== $formed LNil)
                       (case (gslt:first-absence $items)
                         (((some $asking $judgment) (gslt:bad "no proof shows that a judgment has no answer" ($asking $judgment)))
                          ($none (gslt:prove-items $sort $items))))
                       (gslt:bad "a formation judgment restricts the equations" $formed))))
     (case (gslt:bad-in $proved)
       (((some $bad) $bad)
        (none
         (case (gslt:check-items (LCons (gslt:new-item proofs sort $sort (dsort $sort none)) $proved))
           (((Ok $checked) (Ok (gvalue $checked $exports $origins $collections $bare)))
            ($bad $bad))))))))

; ---- the program ----

(= (gslt:refusal $answer)
   (case $answer (((gslt:bad $why $what) (gslt:refused $why $what)) ($refused $refused))))

; In a checker the proof is the input of each judgment, and the rest is
; the answer. A page has the inputs that its judgments declare.
(= (gslt:proof-inputs LNil) LNil)
(= (gslt:proof-inputs (LCons $name $names))
   (let $rest (gslt:proof-inputs $names) (if (condition:is-test $name) $rest (LCons ($name (0)) $rest))))
(= (gslt:transform-page $name $value $inputs)
   (gslt:write-page Inferences $name $value $inputs))
(= (gslt:write-page $target $name $value $inputs)
   (case (gslt:read-presentation $name $value)
     (((Presentation $language (gvalue $items $exports $origins $collections $bare))
       (gslt:compile-judgment-theory $target $language (gvalue $items $exports $origins $collections $bare)
         (if (== $inputs proofs)
             (gslt:proof-inputs (gslt:judgment-names (gslt:items-of-kind judgment $items)))
             LNil) LNil))
      ($refused $refused))))

(= (gslt:transform-with-proofs $name $value)
   (case (scheme:elaborate $value)
     (((Ok $page $_)
       (case (gslt:with-proofs $page)
         (((Ok $checker) (gslt:transform-page $name $checker proofs))
          ($bad (gslt:refusal $bad)))))
      ($bad (gslt:refusal $bad)))))

; A page has a checker when the page itself is accepted. PREPARE changes the
; page before its judgments take proofs.
(= (gslt:compile-checker $prepare $path $theory $library)
   (case (gslt:read-theory-in $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-page $name $value declared)
         (((Compiled $rules $frames $text)
           (case ($prepare $value)
             (((Ok $page) (gslt:transform-with-proofs $name $page))
              ($bad (gslt:refusal $bad)))))
          ($refused $refused))))
      ($refused $refused))))

(= (gslt:compile-with-proofs $path $theory $library)
   (gslt:compile-checker Ok $path $theory $library))
(= (gslt:compile-with-proofs $path $theory $library Firings)
   (gslt:compile-selected-as ProofFirings $path $theory $library () ()))
