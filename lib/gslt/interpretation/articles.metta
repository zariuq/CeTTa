; A derivation article refers to a declaration, its formal parameters
; and its proof children. Project these from the checked source before
; execution introduces auxiliary steps or changes the shape of the goal.

(= (article:parameters LNil) LNil)
(= (article:parameters (LCons ($name $sort) $rest))
   (let $key (gslt:transform-variable inference right LNil LNil $name)
     (LCons (form (LCons $key (LCons (gslt:type-tree LNil $sort) LNil)))
            (article:parameters $rest))))

(= (article:clauses LNil LNil) LNil)
(= (article:clauses (LCons (dinference $name $context $_ $_1) $more)
                    (LCons (GoalClause $name $_2 $head $premises) $rest))
   (let* (($fields (if (== $context LNil) $premises
                       (LCons (form (article:parameters $context)) $premises)))
          ($line (form (LCons (token "infer") (LCons (token $name)
                    (gslt:append $fields (LCons (token "---") (LCons $head LNil))))))))
     (LCons $line (article:clauses $more $rest))))

(= (article:families LNil) LNil)
(= (article:families (LCons $j $rest))
   (LCons (gslt:binary-form "family" (token $j) (token $j)) (article:families $rest)))

(= (article:positions $numeric LNil) LNil)
(= (article:positions $numeric (LCons $i $rest))
   (LCons (token (gslt:format (if $numeric "{}" "$p{}") $i)) (article:positions $numeric $rest)))
(= (article:modes $numeric LNil) LNil)
(= (article:modes $numeric (LCons (JudgmentPorts $j $telescope $in $out $observer) $rest))
   (let $line
     (case ($telescope $observer)
       ((((PortTelescope LNil $types) ordinary)
         (let* (($i (form (LCons (token "in") (article:positions $numeric $in))))
                ($o (form (LCons (token "out") (article:positions $numeric $out))))
                ($order (gslt:select-ports (gslt:append $in $out) $types))
                ($s (form (LCons (token "sorts") (gslt:transform-sort-list $order)))))
           (form (LCons (token "mode") (LCons (token $j) (LCons $i (LCons $o (LCons $s LNil))))))))
        ($other (gslt:bad "an article needs an ordinary judgment signature" $j))))
     (LCons $line (article:modes $numeric $rest))))

(= (article:signature LNil $text) $text)
(= (article:signature (LCons (grule $label $sort $fields $law $notation) $more) $text)
   (let* (($result (gslt:format "(result-sort {} {})\n" (repr $label) (repr $sort)))
          ($line (str:concat $text $result)))
     (article:signature $more (gslt:transform-congruence-ports LNil $label 0 $fields $line))))

; The proof cursor uses the declared context and the exact positions of
; a rewrite when locating its redex again in a supplied witness.
(= (article:frames LNil $body) $body)
(= (article:frames (LCons (ContextPort $head $index $domain) $more) $body)
   (let $detail (case $domain ((none "") ((some $ty) (gslt:format " (body {})" (gslt:transform-type $ty)))))
     (article:frames $more (str:concat $body (gslt:format "(context {} {}{})\n" $head $index $detail)))))
(= (gslt:instances-text (LCons (Instance $sort $from $to $goals $_) $rest))
   (gslt:instance-text $sort "~>" $from $to $goals $rest))
(= (article:locations $lang LNil $body $count $frames $claims)
   (Compiled $count $frames (str:concat $body $claims)))
(= (article:locations $lang (LCons (rewrite $name $types $ps $l $r $binding) $more) $body $count $frames $claims)
   (let* (($rule (rewrite $name $types $ps $l $r $binding))
          ((Readings $positions $instances) (gslt:rewrite-readings $lang $rule))
          ($absent (and (== $instances LNil) (== $positions LNil))))
     (case (gslt:bad-in (if $absent (gslt:missing-formation $rule) $instances))
       (((some $bad) (gslt:refusal $bad))
        (none
         (let* (($line (if (== $instances LNil) ""
                           (gslt:format "(rewrite {}{})\n" (repr $name) (gslt:instances-text $instances))))
                ($here (str:concat (article:frames $positions $body) $line)))
           (article:locations $lang $more $here (+ $count (if (== $instances LNil) 0 1))
                               (+ $frames (gslt:length $positions)) $claims)))))))

(= (article:declarations (language $name $types $terms $equations $rules) $claims $count)
   (let* (($lang (gslt:open-prepared-language (language $name $types $terms $equations $rules)))
          ($body (article:signature $terms "(step one)\n(native-binder lam)\n")))
     (gslt:finish-prepared-language $lang
       (collapse
         (case (gslt:transform-equation-schemas $lang LNil $equations $body)
           (((Equations $prefix) (article:locations $lang $rules $prefix $count 0 $claims))
            ($bad $bad)))))))

(= (article:read $lang (gvalue $items $_ $_1 $_2 $_3) $observations)
   (case (gslt:check-declarations $lang $items $observations)
     (((CheckedJudgments $reading LNil $ports $goals LNil $rows $signature $families $numeric)
       (let* (($modes (article:modes $numeric $ports))
              ($clauses (article:clauses (gslt:declaration-bodies $rows) $goals))
              ($claims (gslt:append $modes (gslt:append (article:families $families) $clauses))))
         (case (gslt:bad-in $claims)
           (((some $bad) (gslt:refusal $bad))
            (none (article:declarations $reading
                    (gslt:format "{}\n{}" (repr $signature) (gslt:inference-text $claims))
                    (gslt:length $clauses)))))))
      ((CheckedJudgments $_4 $formations $_5 $_6 $laws $_7 $_8 $_9 $_10)
       (gslt:refused "the proof reader needs indexed conversion declarations" ($formations $laws)))
      ($failure $failure))))

(= (article:theory $lang $named) (article:read $lang $named LNil))
(= (article:page $name $value)
   (case (gslt:transform-presentation $name $value ())
     (((Presentation $lang $named) (article:theory $lang $named)) ($bad $bad))))

(= (article:checker $name $value)
   (case (scheme:elaborate $value)
     (((Ok $plain $_)
       (case (gslt:with-proofs $plain)
         (((Ok $page)
           (case (gslt:transform-presentation $name $page ())
             (((Presentation $lang (gvalue $items $exports $origins $collections $bare))
               (article:read $lang (gvalue $items $exports $origins $collections $bare)
                 (gslt:proof-inputs (gslt:judgment-names (gslt:items-of-kind judgment $items)))))
              ($bad $bad))))
          ($bad (gslt:refusal $bad)))))
      ($bad (gslt:refusal $bad)))))

(= (article:load $project $path $entry $library)
   (case (gslt:read-theory-in $path $entry $library)
     (((gslt:theory-document $name $value $_) ($project $name $value))
      ($bad $bad))))
