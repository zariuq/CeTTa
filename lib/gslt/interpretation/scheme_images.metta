; Sort schemes contribute a fresh universe and one code constructor per
; declared sort. The item label remains the authored name even when an
; operation uses that spelling. Resolve source and target separately.

(= (scheme:map-kinds $terms LNil) LNil)
(= (scheme:map-kinds $terms (LCons (item $site (lbl sort $name) (dsort $code $_)) $rest))
   (let (some (grule $_2 $_3 $fields $_4 $_5)) (gslt:rule-of $code $terms)
     (LCons ($name (Kind $code (gslt:length $fields))) (scheme:map-kinds $terms $rest))))
(= (scheme:plain-kinds $items LNil) LNil)
(= (scheme:plain-kinds $items (LCons $name $rest))
   (let $arity (case (gslt:family-site $name $items)
                 (((some $site)
                   (case (gslt:declared-family $name $site $items)
                     (((some $_ $fields $_2 $_3) (gslt:length $fields)) (none 0))))
                  (none 0)))
     (LCons ($name (Kind $name $arity)) (scheme:plain-kinds $items $rest))))

(= (scheme:map-alphabet $language $items)
   (case $items
     (((LCons (item (origin sorts sort universe) $_ (dsort $kind none)) $rest)
       (Alphabet $kind (scheme:map-kinds (gslt:language-terms $language)
                          (gslt:declarations-of-kind sort $rest))))
      ($plain (Alphabet none (scheme:plain-kinds $items (gslt:language-types $language)))))))

; Check every declared arity, including the implicit identity entries.
; The constructor action preserves argument positions at the sort level.
(= (scheme:map-codes $terms $names LNil $target) (Images LNil LNil))
(= (scheme:map-codes $terms $names (LCons ($name (Kind $from $arity)) $rest) $target)
   (let $image (gslt:stage-lookup $names $name)
     (case (gslt:lookup-type $target $image)
       (((some (Kind $to $count))
         (if (== $arity $count)
             (case (scheme:map-codes $terms $names $rest $target)
               (((Images $sorts $codes)
                 (Images (if (== $from $to) $sorts (LCons ($from $to) $sorts))
                   (if (== $terms none) $codes
                       (let* (((some (grule $_ $_2 $params $_3 $_4)) (gslt:rule-of $from $terms))
                              ($fields (gslt:param-names $params)))
                         (LCons ($from (Ctor $to (byname $fields $fields))) $codes)))))
                ($bad $bad)))
             (gslt:bad "a sort image must preserve its arity" ($name $arity $image $count))))
        (none (gslt:bad "the interpretation needs a target for each source sort" $name))))))

; In an inductive declaration the sort and the operation naming
; its family share an origin. An unrelated operation with the same
; spelling has no such constraint. Record positional action on all
; family parameters and indices, including the empty telescope.
(= (scheme:formers LNil $items $target $renaming $codes) (Ok $codes))
(= (scheme:formers (LCons (item $origin (lbl sort $name) (dsort $_ $role)) $rest) $items $target $renaming $codes)
   (case (if (== $role inductive) (gslt:declared-family $name $origin $items) none)
     ((none (scheme:formers $rest $items $target $renaming $codes))
      ((some $_2 $_3 $args $_4)
       (let $to (gslt:stage-lookup $renaming $name)
         (case (gslt:sort-origin $to $target)
           (((some $site)
             (case (gslt:family-origin $to $site $target)
               (((some $_5)
                 (scheme:formers $rest $items $target $renaming
                   (LCons ($name (Ctor $to (byname $args $args))) $codes)))
                (none (gslt:bad "an inductive family needs its receiving type former" ($name $to))))))
            (none (gslt:bad "an inductive family needs its receiving sort" ($name $to))))))))))

(= (scheme:include-formers $before $after $names $result)
   (case $result
     (((SortImages $sorts $codes $signature)
       (case (scheme:formers (gslt:declarations-of-kind sort $before) $before $after $names $codes)
         (((Ok $images) (SortImages $sorts $images $signature)) ($bad $bad))))
      ($bad $bad))))

(= (scheme:sort-images $source $before $target $after $pairs $scope)
   (let* (((Alphabet $kind $from) (scheme:map-alphabet $source $before))
          ((Alphabet $next $to) (scheme:map-alphabet $target $after))
          ($domain (gslt:context-names $from))
          ($codomain (gslt:context-names $to)))
     (case (gslt:name-images $domain $codomain $pairs)
       (((Ok $names)
         (scheme:include-formers $before $after $names
          (if (== $next none)
             (if (and (== $kind none) (gslt:all-member (gslt:map-sort-names $names $domain) $codomain))
                 (SortImages $names LNil none)
                 (gslt:bad "the interpretation needs a target for each source sort" $pairs))
             (case (scheme:map-codes (if (== $kind none) none (gslt:language-terms $source)) $names $from $to)
               (((Images $sorts $codes)
                 (SortImages (if (or (== $kind none) (== $kind $next)) $sorts
                                 (LCons ($kind $next) $sorts))
                   $codes (ImageSignature $next $to (gslt:language-terms $target) $scope)))
                ($bad $bad))))))
        ($bad $bad)))))

; A nullary index can be stored as its head in a grammatical annotation.
; Reopen the annotation for the scheme solver. Keep the fresh kind itself
; distinct from object sort codes, including nullary codes.
(= (scheme:image-code $kind (tbase $t))
   (if (or (== $t $kind) (== (get-metatype $t) Expression)) $t (apply $t LNil)))
(= (scheme:image-code $kind (tarrow $a $b))
   (scheme:arrow (scheme:image-code $kind $a) (scheme:image-code $kind $b)))
(= (scheme:image-code $kind (tcoll $k $a))
   (apply (scheme:carrier $k) (LCons (scheme:image-code $kind $a) LNil)))
(= (scheme:image-code $kind (tmulti $a))
   (apply Multi (LCons (scheme:image-code $kind $a) LNil)))
(= (scheme:image-context $kind LNil) LNil)
(= (scheme:image-context $kind (LCons ($x $type) $rest))
   (LCons ($x (scheme:image-code $kind $type)) (scheme:image-context $kind $rest)))

(= (scheme:sort-formals $kind LNil) LNil)
(= (scheme:sort-formals $kind (LCons ($x $type) $rest))
   (if (== $type $kind) (LCons ($x (fvar $x)) (scheme:sort-formals $kind $rest)) LNil))

; The indexed telescope is already resolved. Only its initial sort fields
; are implicit. Instantiate all fields together, so nested occurrences
; and the expected result constrain the same per-use sort variables.
(= (scheme:operator (ImageSignature $kind $ks $ops $caller) $site $label (Fields $fields $values $checks))
   (let (Operator $head $annotation)
        (case $label (((instantiated $name $sorts) (Operator $name (some $sorts))) ($name (Operator $name none))))
     (case (gslt:rule-of $head $ops)
       (((some (grule $name $result $params $tag $mode))
         (let* (($ctx (scheme:image-context $kind (gslt:map-formals $params)))
                ($names (gslt:context-names $ctx))
                ((Profile $vars $type)
                  (case $tag
                    (((indexed $_ $_2 $r) (Profile (gslt:context-names (scheme:sort-formals $kind $ctx)) $r))
                     ($simple (Profile LNil (scheme:image-code $kind (tbase $result)))))))
                ($explicit (and (== $annotation none) (== (gslt:length $values) (gslt:length $names))))
                ($inst (if $explicit LNil (scheme:instance $vars $site)))
                ($arguments (gslt:append (scheme:values $inst) $values))
                ($actual (gslt:append (gslt:replicate (gslt:length $inst) $kind LNil) $fields))
                ($subst (InstantiateFormals $names $arguments))
                ($domains (gslt:edit-patterns $subst 0 (scheme:values $ctx)))
                ($supplied (scheme:annotation $ks $caller $annotation $inst)))
           (Typed (gslt:edit-pattern $subst 0 $type) (apply $name $arguments)
             (gslt:append $supplied (gslt:append (scheme:zip $domains $actual) $checks)))))
        (none (Typed (gslt:bad "an operator template needs a target declaration" $head)
               (apply $head $values) $checks))))))

; Reuse the lexical assignment of the source constructor. A written
; parameter and a term can share a name; a generated suffix alone
; cannot distinguish that case from an authored suffix.
(= (scheme:map-scope none $head $kind $ctx) (scheme:sort-formals $kind $ctx))
(= (scheme:map-scope (some (Signature $kind $_ $ops $_2 $_3)) $head $_4 $_5)
   (case (gslt:rule-of $head $ops)
     (((some (grule $_6 $_7 $fields (scheme $vars $_8) $_9))
       (let (Args $scope $_10) (scheme:reserved $kind $vars (gslt:param-names $fields)) $scope))
      ($plain LNil))))

(= (scheme:induced $head $to $names $body)
   (if (== $body (apply $to (gslt:formal-values $names))) (Ok induced)
       (gslt:bad "a sort constructor image must agree with the sort map" $head)))

(= (scheme:map-body (SortImages $_ $codes none) (grule $head $_2 $_3 $_4 $_5) $body)
   (case (gslt:lookup-type $codes $head)
     (((some (Ctor $to (byname $_6 $names))) (scheme:induced $head $to $names $body))
      (none (Ok $body)))))
(= (scheme:map-body (SortImages $sorts $codes (ImageSignature $kind $ks $ops $scope))
                     (grule $head $sort $params $tag $mode) $body)
   (case (gslt:lookup-type $codes $head)
     (((some (Ctor $to (byname $_ $names)))
       (scheme:induced $head $to $names $body))
      (none
       (let* (($map (gslt:interp-syntax $sorts $codes LNil))
              ($ctx (scheme:image-context $kind (gslt:edit-context $map (gslt:map-formals $params))))
              ($result (case $tag (((indexed $_2 $_3 $r) (gslt:indexed-type $r)) ($plain (tbase $sort)))))
              ($expected (scheme:image-code $kind (gslt:edit-annotation $map $result)))
              ($signature (ImageSignature $kind $ks $ops (scheme:map-scope $scope $head $kind $ctx)))
              ((Typed $got $term $checks) (scheme:term $signature $ctx LNil body $body)))
         (scheme:checked $term (LCons (same $expected $got) $checks)))))))

; Canonical explicit constructor images are checked above. A declaration
; contributes just one constructor action, whether or not it was spelled out.
(= (scheme:changed-codes LNil) LNil)
(= (scheme:changed-codes (LCons ($from (Ctor $to $args)) $rest))
   (let $tail (scheme:changed-codes $rest)
     (if (== $from $to) $tail (LCons ($from (Ctor $to $args)) $tail))))
(= (scheme:install-images LNil $codes) (scheme:changed-codes $codes))
(= (scheme:install-images (LCons ($head $image) $rest) $codes)
   (let $tail (scheme:install-images $rest $codes)
     (if (== $image induced) $tail (LCons ($head $image) $tail))))
