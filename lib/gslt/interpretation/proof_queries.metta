; Project proof search or checking directly from a resolved source value.
; INPUTS is the tuple of input positions of the original judgments.
; DIRECTION is record-proof, check-proof, check-tree or check-statement. RANK is
; none, a natural, or (rank N (suggest TERM ...)). check-proof synthesizes the statement from a proof.
; check-statement receives the proof followed by the whole statement
; in declaration order. It constrains the conclusion before the premises.
;
;   (gslt:proof-projection NAME VALUE DIRECTION INPUTS RANK)
;       gives the Compiled program with a proof port on each judgment.
;   (gslt:proof-question NAME VALUE BODY DIRECTION INPUTS RANK)
;       gives (Question HEAD RULE (Compiled ...)). BODY is a checked
;       premise, optionally under opening and assuming. The query has
;       one port, the proof. Its enclosing rule contributes no height.
;
; For recording, issue (goal (HEAD $p) (@ (answer $p))). To check the
; resulting abstraction, issue (goal (HEAD PROOF) (@ (answer yes))).
;
; In a recording projection the extra proof occupies port zero.
; Translate the requested input positions, preserving their order.
(= (proof-query:shift LNil) LNil)
(= (proof-query:shift (LCons $i $more)) (LCons (+ $i 1) (proof-query:shift $more)))
(= (proof-query:choices $choices LNil) LNil)
(= (proof-query:choices $choices (LCons ($j $ports) $more))
   (let $selected (case (gslt:lookup-type $choices $j)
           ((none $ports)
            ((some $indices) (gslt:list-to-tuple (proof-query:shift $indices)))))
     (LCons ($j $selected) (proof-query:choices $choices $more))))
; Retain the ordinary modes of undecorated side conditions.
(= (proof-query:statement LNil) LNil)
(= (proof-query:statement (LCons (djudgment $j (PortTelescope $_ $types) $_1 $_2) $more))
   (let $tail (proof-query:statement $more)
     (if (proof:test-name $j) $tail
         (LCons ($j (gslt:list-to-tuple (gslt:range-from 0 (gslt:length $types)))) $tail))))
(= (proof-query:project $name $value $direction $inputs)
   (if (or (or (== $direction check-proof) (== $direction check-tree)) (and (== $direction record-proof) (== $inputs LNil)))
       (gslt:transform-with-proofs $name $value $direction)
       (case (gslt:with-proofs $value)
         (((Ok $checker)
           (case (gslt:transform-presentation $name $checker ())
             (((Presentation $lang $page)
               (let* (((gvalue $items $_ $_1 $_2 $_3) $page)
                      ($judgments (gslt:items-of-kind judgment $items))
                      ($choices (gslt:read-projections $inputs (gslt:judgment-names $judgments) LNil))
                      ($positions (if (== $direction check-statement)
                                      (proof-query:statement $judgments)
                                      (proof-query:choices $choices (gslt:proof-inputs record-proof $judgments)))))
                 (gslt:transform-theory-observing $lang $page $positions)))
              ($bad $bad))))
          ($bad (gslt:diagnostic $bad))))))
(= (proof-query:omit $rule LNil) LNil)
(= (proof-query:omit $rule (LCons (Production $name $j $children) $more))
   (if (== $name $rule) $more
       (LCons (Production $name $j $children) (proof-query:omit $rule $more))))
(= (proof-query:checked $name $value $inputs)
   (case (gslt:transform-presentation $name $value ())
     (((Presentation $lang $named)
       (let (gvalue $items $_ $_1 $_2 $_3) $named
         (case (gslt:check-declarations $lang $items $inputs)
           (((CheckedJudgments $reading $forms $ports $clauses $laws $ordinary $sig $families $numeric)
             (ProofPage $lang $named $families))
            ($bad $bad)))))
      ($other $other))))

(= (proof-query:compile $name $value $source $direction $inputs $rank $omit)
   (case (proof-query:project $name $value $direction $inputs)
     (((Compiled $rules $frames $text)
       (let $program (Compiled $rules $frames $text)
         (if (== $rank none) $program
             (let* (((ProofPage $lang $named $families) $source)
                    ($sites (family:positions $named $families))
                    ($counted (case $omit ((none $sites) ((some $label) (proof-query:omit $label $sites))))))
               (case (family:bound $program $counted (proof-query:height $rank))
                 (((Compiled $n $m $text2)
                   (let $limited (Compiled $n $m $text2)
                     (if (== $direction record-proof)
                         (operand:project $lang $named $inputs $rank $limited)
                         $limited)))
                  ($problem $problem)))))))
      ($bad $bad))))

(= (proof-query:question $name (gvalue $items $exports $origins $collections $bare) $body $direction $inputs $rank)
   (let* (($prefix (hyp:prefix "Sequent_" (hyp:labels $items)))
          ($head (str:concat $prefix "ask"))
          ($rule (str:concat $prefix "apply"))
          ($port (hyp:relation $head LNil 0))
          ($clause (hyp:rule $rule LNil (LCons $body LNil) (judgment $head LNil)))
          ($added (gslt:append $items (LCons $port (LCons $clause LNil))))
          ($value (gvalue $added $exports $origins $collections $bare)))
     (case (proof-query:checked $name $value $inputs)
       (((ProofPage $lang $named $families)
         (case (proof-query:compile $name $value (ProofPage $lang $named $families) $direction $inputs $rank (some $rule))
           (((Compiled $n $m $text) (Question $head $rule (Compiled $n $m $text)))
            ($problem $problem))))
        ($bad $bad)))))

; Check the given signature before adding a private entry. An unknown
; judgment in the caller's page must not be repaired by the entry.
(= (proof-query:source $name $value $question $direction $inputs $rank)
   (case (scheme:elaborate $value)
     (((Ok $page $_)
       (case (proof-query:checked $name $page $inputs)
         (((ProofPage $lang $named $families)
           (case $question
             ((none (proof-query:compile $name $page (ProofPage $lang $named $families) $direction $inputs $rank none))
              ((some $body) (proof-query:question $name $page $body $direction $inputs $rank)))))
          ($other $other))))
      ($bad (gslt:diagnostic $bad)))))

(= (proof-query:height $rank)
   (case $rank (((rank $n $_) $n) ($n $n))))
(= (proof-query:valid $rank)
   (case $rank
     (((rank $n $offers)
       (if (and (price:natural $n) (== (get-metatype $offers) Expression))
           (case (gslt:tuple-list $offers)
             (((LCons suggest $values) (gslt:all-fields operand:closed $values))
              ($_ False)))
           False))
      ($n (or (== $n none) (price:natural $n))))))

(= (proof-query:request $name $value $question $direction $inputs $rank)
   (if (not (or (== $direction check-statement) (or (== $direction record-proof) (or (== $direction check-proof) (== $direction check-tree)))))
       (gslt:no-reading $direction)
       (if (not (== (get-metatype $inputs) Expression))
           (gslt:invalid "expected a list of judgment observations" $inputs)
           (if (proof-query:valid $rank)
               (proof-query:source $name $value $question $direction (gslt:tuple-list $inputs) $rank)
               (if (== (get-metatype $rank) Expression)
                   (gslt:invalid "a ranked suggestion requires closed arguments" $rank)
                   (gslt:invalid "a proof rank is a natural number" $rank))))))

(= (gslt:proof-projection $name $value $direction $inputs $rank)
   (gslt:reply-or-hold (proof-query:request $name $value none $direction $inputs $rank)
     gslt:proof-projection ($name $value $direction $inputs $rank)))
(= (gslt:proof-question $name $value $body $direction $inputs $rank)
   (gslt:reply-or-hold (proof-query:request $name $value (some $body) $direction $inputs $rank)
     gslt:proof-question ($name $value $body $direction $inputs $rank)))
