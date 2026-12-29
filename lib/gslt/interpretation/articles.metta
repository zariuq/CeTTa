; An article refers to source sites and the telescope of each proof.
; Read them before execution introduces its auxiliary steps. Only the
; ordinary scoped compiler emits instructions.

(= (article:parameters LNil) LNil)
(= (article:parameters (LCons ($name $sort) $rest))
   (let $key (gslt:transform-variable inference right LNil LNil $name)
     (LCons (form (LCons $key (LCons (gslt:type-tree LNil $sort) LNil)))
            (article:parameters $rest))))

; A site identifies its complete checked declaration, including premise
; order. A route additionally compares the actual scoped operands modulo
; renaming inside the source book. A digest never authorizes transport.
(= (article:sites LNil LNil) (Sites "" LNil))
(= (article:sites (LCons (dinference $name $context $_ $_1) $more)
                  (LCons (GoalClause $name $_2 $head $premises) $rest))
   (let* (((Sites $tail $keys) (article:sites $more $rest))
          ((form (LCons (token $judgment) $_3)) $head)
          ($params (form (article:parameters $context)))
          ($source (gslt:transform-text (form (LCons $params (LCons $head $premises)))))
          ($key (sha256 $source))
          ($line (gslt:format "(rule-site {} {} {} {})\n{}"
                  $name (gslt:transform-text $params) $judgment (repr $key) $tail)))
     (Sites $line (LCons $source $keys))))

(= (article:signature $term-rules $signature $ports)
   (gslt:format "{}{}\n{}" (signature:terms $term-rules "(native-binder lam)\n")
     (repr $signature) (signature:ports $ports)))

; Validate the same readings as the executable page without publishing
; either endpoint or any instructions in a declaration table.
(= (article:frames LNil $body) $body)
(= (article:frames (LCons (ContextPort $head $index $domain) $more) $body)
   (let $detail (case $domain ((none "") ((some $ty) (gslt:format " (body {})" (gslt:transform-type $ty)))))
     (article:frames $more (gslt:format "{}(focus-port {} {}{})\n" $body $head $index $detail))))

(= (article:identity $kind $name $rule $readings)
   (let $key (sha256 (repr $rule))
     (gslt:format "({} {} {} {})\n" $kind (repr $name) (gslt:length $readings) (repr $key))))
(= (article:locations $lang LNil $body $count $frames $claims)
   (Declarations $count $frames (str:concat $body $claims)))
(= (article:locations $lang (LCons $rule $more) $body $count $frames $claims)
   (let* (((rewrite $name $_ $_1 $_2 $_3 $_4) $rule)
          ((Readings $positions $instances) (gslt:rewrite-readings $lang $rule))
          ($absent (and (== $instances LNil) (== $positions LNil))))
     (case (gslt:bad-in (if $absent (gslt:missing-formation $rule) $instances))
       (((some $bad) (gslt:diagnostic $bad))
        (none
         (let* (($line (if (== $instances LNil) "" (article:identity "step-site" $name $rule $instances)))
                ($here (str:concat (article:frames $positions $body) $line)))
           (article:locations $lang $more $here (+ $count (if (== $instances LNil) 0 1))
                               (+ $frames (gslt:length $positions)) $claims)))))))

(= (article:laws $lang LNil $rules $text $count $claims)
   (article:locations $lang $rules $text $count 0 $claims))
(= (article:laws $lang (LCons $rule $more) $rules $text $count $claims)
   (case (gslt:law-readings $lang LNil $rule)
     (((Alternatives $ordinary LNil)
       (let* (((equation $name $_ $_1 $_2 $_3 $_4) $rule)
              ($site (article:identity "law-site" $name $rule $ordinary)))
         (article:laws $lang $more $rules (str:concat $text $site) $count $claims)))
      ($failure $failure))))

(= (article:declarations (language $name $types $terms $equations $rules) $signature $ports $count $claims)
   (let* (($lang (gslt:open-prepared-language (language $name $types $terms $equations $rules)))
          ($body (article:signature $terms $signature $ports)))
     (gslt:finish-prepared-language $lang
       (collapse (article:laws $lang $equations $rules $body $count $claims)))))

(= (article:table $lang (gvalue $items $_ $_1 $_2 $_3) $route)
   (case (gslt:check-declarations $lang $items LNil)
     (((CheckedJudgments $reading LNil $ports $goals LNil $rows $signature $_4 $_5)
       (let* (((Sites $sites $keys) (article:sites (gslt:declaration-bodies $rows) $goals))
              ($table (article:declarations $reading $signature $ports (gslt:length $rows) $sites)))
         (if $route (RouteTable $table (gslt:list-to-tuple $keys)) $table)))
      ((CheckedJudgments $_6 $formations $_7 $_8 $laws $_9 $_10 $_11 $_12)
       (gslt:no-reading ($formations $laws)))
      ($failure $failure))))

(= (article:page $name $value)
   (case (gslt:transform-presentation $name $value ())
     (((Presentation $lang $named) (article:table $lang $named False)) ($bad $bad))))

; A layout tells the reader which parameters and child witnesses occur
; in the proof constructor. The receiving Transform checks all premises.
(= (article:layouts LNil LNil) LNil)
(= (article:layouts (LCons (dinference $name $context $_ $_1) $more)
                    (LCons (GoalClause $name $_2 (form (LCons $head (LCons $proof $_3))) $_4) $rest))
   (let $row (form (LCons (token "proof-fields") (LCons (token $name)
                   (LCons (form (article:parameters $context)) (LCons $head (LCons $proof LNil))))))
     (LCons $row (article:layouts $more $rest))))

(= (article:interface $lang $items)
   (let $observations (gslt:proof-inputs check-proof (gslt:items-of-kind judgment $items))
     (case (gslt:check-declarations $lang $items $observations)
       (((CheckedJudgments $reading LNil $ports $goals LNil $rows $signature $_ $_1)
         (let* (($prefix (article:signature (gslt:language-terms $lang) $signature $ports))
                ($fields (article:layouts (gslt:declaration-bodies $rows) $goals)))
           (Declarations 0 0 (str:concat $prefix (gslt:inference-text $fields)))))
        ((CheckedJudgments $_2 $formations $_3 $_4 $laws $_5 $_6 $_7 $_8)
         (gslt:no-reading ($formations $laws)))
        ($bad $bad)))))

(= (article:proof-interface $name $value)
   (case (scheme:elaborate $value)
     (((Ok $plain $_)
       (case (gslt:with-proofs $plain)
         (((Ok $page)
           (case (gslt:transform-presentation $name $page ())
             (((Presentation $lang (gvalue $items $_1 $_2 $_3 $_4))
               (article:interface $lang $items))
              ($bad $bad))))
          ($bad (gslt:diagnostic $bad)))))
      ($bad (gslt:diagnostic $bad)))))

(= (article:load $project $path $entry $library)
   (case (gslt:read-theory-in $path $entry $library)
     (((gslt:theory-document $name $value $_) ($project $name $value))
      ($bad $bad))))
