; A final-space observation starts at a closed bag. Each source step must
; have the form A + R -> B + R with a single untouched remainder R.
; The scoped compiler forms A and B, including all binder occurrences.
; Removing only the common outer remainder gives a multiset take and make.
; The host may schedule these rules once the actual input is known.

(= (gslt:compile-outcomes $path $theory $library $initial)
   (gslt:compile-transform-in $path $theory $library (FinalSpace $initial) ()))

(= (gslt:planned-outcomes $path $theory $library $initial $profile $workers)
   (case (gslt:compile-outcomes $path $theory $library $initial)
     (((Compiled $_rules $_frames $program) (tcalc:planned-outcomes $program $profile $workers))
      ($refusal $refusal))))

; Only the root carrier opens. Its elements can contain higher-order
; fields, but a collection or the whole store under a field would require
; another matching or congruence policy.
(= (gslt:local-type $world $type)
   (case $type
     (((tbase $sort) (and (== (get-type $sort) String) (not (== $sort $world))))
      ((tarrow $dom $cod) (and (gslt:local-type $world $dom) (gslt:local-type $world $cod)))
      ($_ False))))

(= (gslt:local-fields $world LNil) True)
(= (gslt:local-fields $world (LCons $param $tail))
   (let $local (case $param
                (((pabs $_ $_n $type) (gslt:local-type $world $type))
                 ((psimple $_n $type) (gslt:local-type $world $type))
                 ($_ False)))
     (and $local (gslt:local-fields $world $tail))))

(= (gslt:local-constructors $world $bag LNil) True)
(= (gslt:local-constructors $world $bag (LCons $row $tail))
   (case $row
     (((grule $label $result $params none $_rep)
       (if (or (== $label $bag)
               (and (gslt:local-type $world (tbase $result)) (gslt:local-fields $world $params)))
           (gslt:local-constructors $world $bag $tail)
           False))
      ($_ False))))

; A declaration can have an additional formation at a structural
; HashBag type. Select exactly the formation at the observed sort.
(= (gslt:world-instances $world LNil) LNil)
(= (gslt:world-instances $world (LCons $item $rest))
   (let $more (gslt:world-instances $world $rest)
     (case $item
       (((Instance $at $from $to LNil $_schema)
         (if (== $world $at) (LCons ($from $to) $more) $more))
        ($_ (LCons invalid $more))))))

(= (gslt:unframe $bag $term)
   (case $term
     (((form (LCons (token $head) $parts))
       (case (gslt:reverse $parts)
         (((LCons (form (LCons (token "@rest") (LCons (token $rest) LNil))) $prior)
           (if (== (repr $bag) $head) (Framed $rest (gslt:reverse $prior)) none))
          ($_ none))))
      ($_ none))))

(= (gslt:space-line $label $bag $lhs $rhs)
   (case ((gslt:unframe $bag $lhs) (gslt:unframe $bag $rhs))
     ((((Framed $r $take) (Framed $r $make))
       (Ok (gslt:format "(rule {} (take {}) (make {}))\n" $label
                         (gslt:transform-join $take) (gslt:transform-join $make))))
      ($_ (gslt:refused "the formed rule must retain the same outer bag remainder" $label)))))

(= (gslt:space-reading $lang $world $bag $rule)
   (case $rule
     (((rewrite $label $_ctx LNil (coll bag $before (some $r)) (coll bag $after (some $r)) $_scope)
       (if (or (or (== $before LNil) (not (gslt:display-name $label)))
               (gslt:member $r (gslt:names-list (gslt:append $before $after))))
           (gslt:refused "expected a named nonempty take independent of the remainder" $label)
           (case (gslt:rewrite-readings $lang $rule)
             (((Readings LNil $cases)
               (case (gslt:world-instances (repr $world) $cases)
                 (((LCons ($lhs $rhs) LNil) (gslt:space-line $label $bag $lhs $rhs))
                  ($_ (gslt:refused "expected a unique unconditional step at the store sort" $label)))))
              ($_ (gslt:refused "a contextual rule needs its focus" $label))))))
      ((rewrite $label $_1 $_2 $_3 $_4 $_5)
       (gslt:refused "expected an unconditional bag rule preserving its remainder" $label)))))

(= (gslt:space-lines $lang $world $bag LNil $body) (Ok $body))
(= (gslt:space-lines $lang $world $bag (LCons $rule $rules) $body)
   (case (gslt:space-reading $lang $world $bag $rule)
     (((Ok $line) (gslt:space-lines $lang $world $bag $rules (str:concat $body $line)))
      ($refusal $refusal))))

(= (gslt:space-seed $lang $type LNil $body) (Ok $body))
(= (gslt:space-seed $lang $type (LCons $atom $rest) $body)
   (case (gslt:transform-object-at $lang $type LNil $atom)
     (((gslt:refused $why $where) (gslt:refused $why $where))
      ($text (gslt:space-seed $lang $type $rest (gslt:format "{}{}\n" $body $text))))))

(= (gslt:initial-space $lang $type $initial $body $count)
   (case (gslt:read-term (gslt:pattern-reader) $lang $initial)
     (((coll bag $atoms none)
       (if (== (gslt:names-list $atoms) LNil)
           (case (gslt:space-seed $lang $type $atoms $body)
             (((Ok $text) (Compiled $count 0 $text)) ($refusal $refusal)))
           (gslt:refused "the initial space has a free variable" $initial)))
      ((gslt:refused $why $where) (gslt:refused $why $where))
      ($_ (gslt:refused "the initial space must be a closed bag" $initial)))))

(= (gslt:space-program $lang $initial)
   (let (language $_name $_types $terms $equations $rules) $lang
     (case ((gslt:bare-rules $terms) $equations)
       ((((LCons (grule $bag $world (LCons (psimple $_xs (tcoll bag (tbase $elem))) LNil) none bare) LNil) LNil)
         (if (or (== $world $elem) (not (gslt:local-constructors $world $bag $terms)))
             (gslt:refused "only the root of a final space may be a collection" $world)
             (case (gslt:space-lines $lang $world $bag $rules "(step one)\n(store multiset)\n(observe outcomes)\n")
               (((Ok $body) (gslt:initial-space $lang (tbase $elem) $initial $body (gslt:length $rules)))
                ($refusal $refusal)))))
        ($_ (gslt:refused "expected one bare bag without equations or implicit units" (gslt:bare-rules $terms)))))))

(= (gslt:outcome-program $language (gvalue $items $_x $_y $_z $_w) $initial)
   (case ((gslt:judgment-presentation $items) (gslt:literal-carriers $items))
     ((((JudgmentPresentation LNil LNil LNil) LNil)
       (case (gslt:document-language by-kind $language)
         (((gslt:language $lang) (gslt:space-program $lang $initial))
          ($refused $refused))))
      ($_ (gslt:refused "a final space requires a closed constructor and rewrite presentation" $initial)))))
