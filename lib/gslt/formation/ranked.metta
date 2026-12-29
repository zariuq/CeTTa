; The module rule exporter admits a single-sorted relation with no
; constructor declarations. Its operation interface consists of the
; constructor heads and arities actually used by the typed rules. Query
; heads remain relations, with the arguments supplied by the rule.
;
; The closed Descriptor tables have the dual convention. All leaves
; are declared constants and an application groups their values into
; a record. This does not extend an ordinary typed constructor signature.

(= (ranked:fields $sort $n)
   (if (== $n 0) LNil
       (LCons (psimple (format-args "field.{}" ($n)) (tbase $sort)) (ranked:fields $sort (- $n 1)))))

(= (ranked:term $terms $ctx $next $subject)
   (case $subject
     (((fvar $name) (if (gslt:member $name $ctx) $next (LCons outside $next)))
      ((apply $name $args)
       (if (not (== (get-type $name) String)) (LCons outside $next)
           (if (and (not (== $terms LNil)) (== $args LNil))
               (if (gslt:is-none (gslt:rule-of $name $terms)) (LCons outside $next) $next)
               (if (and (not (== $terms LNil)) (not (gslt:is-none (gslt:rule-of $name $terms))))
                   (LCons outside $next)
                   (LCons ($name (gslt:length $args)) (ranked:arguments $terms $ctx $next $args))))))
      ($_ (LCons outside $next)))))
(= (ranked:arguments $terms $ctx $next LNil) $next)
(= (ranked:arguments $terms $ctx $next (LCons $x $xs))
   (ranked:term $terms $ctx (ranked:arguments $terms $ctx $next $xs) $x))
(= (ranked:premises $ctx $next LNil) $next)
(= (ranked:premises $ctx $next (LCons $p $ps))
   (let $tail (ranked:premises $ctx $next $ps)
     (case $p
       (((step $l $r) (ranked:term LNil $ctx (ranked:term LNil $ctx $tail $r) $l))
        ((query $_ $args) (ranked:arguments LNil $ctx $tail $args))
        ($_ (LCons outside $tail))))))

(= (ranked:bindings $sort LNil) True)
(= (ranked:bindings $sort (LCons ($x $type) $more))
   (and (== $type (tbase $sort)) (ranked:bindings $sort $more)))
(= (ranked:heads $sort $terms LNil) LNil)
(= (ranked:heads $sort $terms (LCons $rule $more))
   (let $tail (ranked:heads $sort $terms $more)
     (case $rule
       (((rewrite $_ $ctx $ps $l $r none)
         (if (ranked:bindings $sort $ctx)
             (let $names (gslt:context-names $ctx)
               (ranked:term LNil $names (ranked:term LNil $names (ranked:premises $names $tail $ps) $r) $l))
             (LCons outside $tail)))
        ((equation $_ LNil LNil $l $r none) (ranked:term $terms LNil (ranked:term $terms LNil $tail $r) $l))
        ($_ (LCons outside $tail))))))

(= (ranked:operators $sort $terms LNil) $terms)
(= (ranked:operators $sort $terms (LCons ($name $arity) $rest))
   (LCons (grule $name $sort (ranked:fields $sort $arity) none bare)
          (ranked:operators $sort $terms $rest)))
(= (ranked:complete $sort $terms $rows)
   (let $heads (ast:dedup-fast (ranked:heads $sort $terms $rows))
     (if (gslt:member outside $heads) $terms (ranked:operators $sort $terms $heads))))
(= (ranked:constants LNil) True)
(= (ranked:constants (LCons $rule $more))
   (case $rule (((grule $_ "Descriptor" LNil none bare) (ranked:constants $more)) ($_ False))))
(= (ranked:signature $types $terms $eqs $rules $items)
   (case ($types $terms $eqs $rules)
     ((((LCons $sort LNil) LNil LNil (LCons $row $more))
       (if (and (== (gslt:items-of-kind sort $items) (LCons (dsort $sort none) LNil))
                (== (gslt:length $items) (+ 1 (gslt:length $rules))))
           (ranked:complete $sort LNil $rules) LNil))
      (((LCons "Descriptor" LNil) (LCons $leaf $rest) (LCons $row $more) LNil)
       (if (and (and (ranked:constants $terms) (== (gslt:items-of-kind sort $items) (LCons (dsort "Descriptor" none) LNil)))
                (== (gslt:length $items) (+ 1 (+ (gslt:length $terms) (gslt:length $eqs)))))
           (ranked:complete "Descriptor" $terms $eqs) $terms))
      ($_ $terms))))
