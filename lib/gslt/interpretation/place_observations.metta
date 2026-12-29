!(import! &self "signature_terms.metta")

; A receiver for place analysis needs the checked formation relation and
; the public one-step observation. Both come from one resolved source.
; Only a simple, unconditional change of head can exchange places. Keep
; every field of other declarations in the observed term.

(= (places:parameters LNil) True)
(= (places:parameters (LCons (token $name) $tail))
   (and (str:starts-with $name "$") (places:parameters $tail)))
(= (places:parameters (LCons (form $_) $_1)) False)

(= (places:links LNil $more) $more)
(= (places:links (LCons $instance $rest) $more)
   (case $instance
     (((Instance $sort (form (LCons (token $from) $args)) (form (LCons (token $to) $args)) LNil $_)
       (if (and (and (str:starts-with $sort "\"") (places:parameters $args))
                (and (== (gslt:dedup $args) $args)
                     (and (str:starts-with $from "\"") (str:starts-with $to "\""))))
           (places:links $rest (LCons (Turn (parse $from) (parse $to) (+ 1 (gslt:length $args))) $more))
           none))
      ($other none))))

; A single opening descends through one binder. A higher result
; could still be a function there. Do not equate positions beneath
; those additional abstractions without a separate opening.
(= (places:one-binder $lang $op $i)
   (case (gslt:find-rule (parse $op) (gslt:language-term-index $lang))
     (((some (grule $_ $_1 $params $_2 $_3))
       (case (gslt:nth $params $i)
         (((some $param)
           (case (gslt:parameter-type $param)
             (((some (tarrow $_4 (tbase $_5))) True)
              ($other False))))
          ($other False))))
      ($other False))))
(= (places:frames $lang LNil $more) $more)
(= (places:frames $lang (LCons (ContextPort $op $i $domain) $tail) $more)
   (if (if (== $domain none) True (places:one-binder $lang $op $i))
       (let $row (if (== $domain none) (Through (parse $op) $i) (Into (parse $op) $i Any))
         (places:frames $lang $tail (LCons $row $more)))
       none))

(= (places:analysis $lang LNil $links $frames)
   (Independent (gslt:list-to-tuple (gslt:dedup $links)) (gslt:list-to-tuple (gslt:dedup $frames))))
(= (places:analysis $lang (LCons $rule $more) $links $frames)
   (let* (((Readings $ports $instances) (gslt:rewrite-readings $lang $rule))
          ($next (places:links $instances $links))
          ($openings (places:frames $lang $ports $frames)))
     (if (or (== $next none) (== $openings none)) Whole
         (places:analysis $lang $more $next $openings))))

; Inspect the outer constructor before trying any sort aliases. The
; continuation receives its actual result sort after all fields have
; checked, including the dependent indices determined by earlier ones.
(= (places:inspection $language $items $program $terms $laws)
   (let* (($transport (if $laws
                    (conversion:contexts Inspect (inhabitant:constant-sorts $terms $items) $terms LNil) LNil))
          ($base (if (== $transport LNil) (formation:preamble $language) $program))
          ($ask ("sort" "(take (place-sort $v)) (make (inspect (e. empty) (e. $s) (e. $v) (@ (answer $s))))"))
          ($rows (LCons $ask (gslt:append $transport (formation:clauses $language $items))))
          ($rules (gslt:step-lines (image:unused $base "place.") $rows LNil)))
     (str:concat $base (gslt:inference-text $rules))))

(= (places:projection $language $named)
   (case (gslt:compile-declarations $language $named LNil)
     (((Compiled $_ $_1 $program)
       (let* (((language $_2 $_3 $terms $equations $rules) $language)
              ((gvalue $items $_4 $_5 $_6 $_7) $named)
              ($laws (stage:with-laws $program))
              ($kinds (places:inspection $language $items $program $terms $laws))
              ((Algebras $text) (gslt:transform-algebras (gslt:index-terms $terms) $terms ""))
              ($signature (signature:terms $terms $text))
              ($fixed (and (== $equations LNil) (formation:fixed-grammar $terms)))
              ($shape (if $fixed (places:analysis $language $rules LNil LNil) Whole)))
         (Places $signature $kinds (stage:paths $program "") (if $laws Modulo Literal) $shape)))
      ($bad $bad))))

(= (gslt:compile-places $path $entry $library)
   (case (gslt:read-theory-file $path $entry $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:program-presentation $name $value () $blocks)
         (((Presentation $language $named) (places:projection $language $named))
          ($bad $bad))))
      ($other (gslt:reply-or-hold $other gslt:compile-places ($path $entry $library))))))
