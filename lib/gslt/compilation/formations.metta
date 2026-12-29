; Invert the signature of a checked presentation. Each request supplies
; the entire value. A constructor consumes one layer, then checks the
; fields at the types determined by the preceding fields. No request
; searches for inhabitants.
;
;   (gslt:compile-formations FILE THEORY LIBRARY)
;   (formation SORT VALUE)   yields (answer formed) on success.
;
; The environment passed to sort and value closures is the one used for
; a focus. A binder extends it with a pair, and only its body sees the
; newly bound variable.

(= (formation:basics)
   (let* (($outer (frame:parent "p")) ($x (frame:variable "p"))
          ($extended (gslt:format "(p. (variable (@apply $a {}) {} (@apply $g {})))" $outer $x $outer))
          ($domain (gslt:format "(p. (@apply $b {}))" $outer))
          ($dependent (gslt:format "(p. (@apply $b {} {}))" $outer $x))
          ($body (gslt:format "(p. (@apply $f {} {}))" $outer $x)))
     (gslt:tuple-list (
       ("inspect" "(take (well $g $s $v $k)) (make (inspect $g $s $v $k))")
       ("arrow" "(take (kind $g (e. (Arrow (@apply $a e) (@apply $b e))) $k)) (make (kind $g $a (@ (kind $g $b $k))))")
       ("pi" (gslt:format "(take (kind $g (e. (Pi (@apply $a e) (x. (@apply $b e x)))) $k)) (make (kind $g $a (@ (kind {} {} $k))))" $extended $dependent))
       ("lambda" (gslt:format "(take (inspect $g (e. (Arrow (@apply $a e) (@apply $b e))) (e. (x. (@apply $f e x))) $k)) (make (well {} {} {} $k))" $extended $domain $body))
       ("dependent" (gslt:format "(take (inspect $g (e. (Pi (@apply $a e) (x. (@apply $b e x)))) (e. (x. (@apply $f e x))) $k)) (make (well {} {} {} $k))" $extended $dependent $body))
       ("free" "(take (inspect $g $s (e. ((Free (@apply $s e)) $name)) $k)) (make (kind $g $s $k))")
       ("variable" "(take (inspect (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $v $k)) (make (lookup (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $v $k))")
       ("here" "(take (lookup (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $a $x $k)) (make (* $k))")
       ("there" "(take (lookup (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $v $k)) (make (lookup $g $s $v $k))")
     ))))

; Source scopes distinguish inductive universes from the fresh universe
; of a polymorphic presentation. Their names can collide with ordinary
; constructors, so read the actual declarations after elaboration.
(= (formation:worlds $index LNil) LNil)
(= (formation:worlds $index (LCons (item $origin $label $body) $more))
   (let $tail (formation:worlds $index $more)
     (case ($origin $body)
       ((((origin sorts sort universe) (dsort $kind $_info)) (LCons $kind $tail))
        (($_ (dsort $sort inductive))
         (case (gslt:rule-of $sort $index)
           (((some (grule $head $world $_fields (indexed $_names $_types $result) $_notation))
             (LCons $world $tail))
            ($other $tail))))
        ($other $tail)))))
(= (formation:universe LNil $rest) $rest)
(= (formation:universe (LCons $kind $more) $rest)
   (let $s (repr $kind)
     (LCons ((str:concat "parameter." $kind)
             (gslt:format "(take (kind (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) $s $k)) (make (lookup (e. (variable (@apply $a e) (@apply $x e) (@apply $g e))) (e. {}) $s $k))" $s))
       (LCons ((str:concat "free-type." $kind)
               (gslt:format "(take (kind $g (e. ((Free {}) $name)) $k)) (make (kind $g (e. {}) $k))" $s $s))
         (formation:universe $more $rest)))))
(= (formation:sort-value $result LNil) False)
(= (formation:sort-value $result (LCons $kind $more))
   (if (== $result (repr $kind)) True (formation:sort-value $result $more)))

; Matching a named container returns a structural tail. The tail has
; the carrier sort even when its enclosing operator returns another
; sort. Rechecking it as another instance of the operator loses every
; nonempty named container.
(= (formation:collection $key $sort $head $element $tail-sort $rest)
   (LCons ((str:concat "empty." $key)
            (gslt:format "(take (inspect $g (e. {}) (e. ({})) $k)) (make (* $k))" $sort $head))
     (LCons ((str:concat "member." $key)
              (gslt:format "(take (inspect $g (e. {}) (e. ({} (@apply $x e) (@rest (@apply $xs e)))) $k)) (make (well $g (e. {}) $x (@ (well $g (e. {}) $xs $k))))"
                 $sort $head $element $tail-sort)) $rest)))
(= (formation:collections LNil $rest) $rest)
(= (formation:collections (LCons $kind $more) $rest)
   (let* (($name (gslt:collection-type-name $kind))
          ($sort (gslt:format "({} (@apply $a e))" $name))
          ($tail (formation:collections $more $rest)))
     (LCons ((str:concat "kind." $name)
             (gslt:format "(take (kind $g (e. {}) $k)) (make (kind $g $a $k))" $sort))
       (formation:collection $name $sort $sort "(@apply $a e)" $sort $tail))))

; Free indices in both the result and later domains refer to the same
; field closure. Separate names protect the non-index arguments.
(= (formation:fields $prefix $bindings LNil) (Fields "" "$next" $bindings))
(= (formation:fields $prefix $bindings (LCons (Field $key $_ $type) $more))
   (let* (($slot (gslt:format "{}{}" $prefix (gslt:length $more)))
          ($added (LCons (OpeningName $key $slot) $bindings))
          ((Fields $args $rest $all) (formation:fields $prefix $added $more))
          ($sort (formation:sort $bindings $type))
          ($ask (gslt:format "(@ (well $context (e. {}) {} {}))" $sort $slot $rest)))
     (Fields (gslt:format " (@apply {} e){}" $slot $args) $ask $all)))
(= (formation:sort $bindings $tree)
   (gslt:transform-text (inhabitant:instantiate $bindings (gslt:focus-term "e" $tree))))
(= (formation:field-name (Field $name $_ $_1)) (LCons $name LNil))
(= (formation:operator $worlds $id $rule (Constructor $_ $name $sort $fields) $rest)
   (let* (($prefix (gslt:local-prefix "$input_" (gslt:collect-fields formation:field-name $fields)))
          ((Fields $args $ask $bindings) (formation:fields $prefix LNil $fields))
          ($result (formation:sort $bindings $sort))
          ($head (repr $name)) ($term (gslt:format "({}{})" $head $args))
          ($with-type (if (formation:sort-value $result $worlds)
             (LCons ((str:concat "index." $id)
                     (gslt:format "(take (kind $context (e. {}) $next)) (make (* {}))" $term $ask)) $rest)
             $rest)))
     (case (gslt:bare-carrier $rule)
       (((some ($kind $element))
         (formation:collection $id $result $head (gslt:transform-type $element)
             (gslt:transform-type (tcoll $kind $element)) $with-type))
        (none
         (LCons ((str:concat "constructor." $id)
                 (gslt:format "(take (inspect $context (e. {}) (e. {}) $next)) (make (* {}))" $result $term $ask))
                $with-type))))))
(= (formation:operators $worlds LNil LNil $i $rest) $rest)
(= (formation:operators $worlds (LCons $rule $rules) (LCons $signature $signatures) $i $rest)
   (formation:operator $worlds (repr $i) $rule $signature (formation:operators $worlds $rules $signatures (+ $i 1) $rest)))

; A constant sort occurs as a name in a declaration and a nullary
; constructor in a type parameter. Try the two presentations once,
; then inspect the value. No transition between aliases can loop.
(= (formation:fixed $name $s $rest)
   (LCons ((str:concat "sort." $name) (gslt:format "(take (kind $g (e. {}) $k)) (make (* $k))" $s)) $rest))
(= (formation:sorts $worlds $index LNil $i $rest) $rest)
(= (formation:sorts $worlds $index (LCons $sort $more) $i $rest)
   (let* (($s (repr $sort)) ($id (repr $i))
          ($tail (formation:sorts $worlds $index $more (+ $i 1) $rest)))
     (case (gslt:rule-of $sort $index)
       (((some (grule $_head $result $fields $_law $_repr))
         (if (gslt:member $result $worlds)
             (if (== $fields LNil)
                 (formation:fixed $id $s
                   (LCons ((str:concat "unbox." $id)
                     (gslt:format "(take (well $g (e. ({})) $v $k)) (make (inspect $g (e. {}) $v $k))" $s $s))
                     (LCons ((str:concat "box." $id)
                       (gslt:format "(take (well $g (e. {}) $v $k)) (make (inspect $g (e. ({})) $v $k))" $s $s)) $tail)))
                 $tail)
             (formation:fixed $id $s $tail)))
        ($_ (formation:fixed $id $s $tail))))))

; A fixed ground sort in a simply typed signature can inspect only
; fixed sorts and the domains and ranges of arrows. In that case no
; recursive request can consume a structural collection. Keep the
; open checker for dependent signatures and arbitrary incoming sorts.
(= (formation:fixed-type $type)
   (case $type
     (((tbase $s) (== (get-type $s) String))
      ((tarrow $a $b) (and (formation:fixed-type $a) (formation:fixed-type $b)))
      ($_ False))))
(= (formation:fixed-fields LNil) True)
(= (formation:fixed-fields (LCons $p $ps))
   (case (gslt:parameter-type $p)
     (((some $t) (if (formation:fixed-type $t) (formation:fixed-fields $ps) False))
      ($_ False))))
(= (formation:fixed-grammar LNil) True)
(= (formation:fixed-grammar (LCons (grule $label $result $params $laws $notation) $more))
   (if (and (== $laws none) (and (== (get-type $result) String) (formation:fixed-fields $params)))
       (formation:fixed-grammar $more) False))
(= (formation:carriers $language $sort)
   (if (and (== (get-type $sort) String) (formation:fixed-grammar (gslt:language-terms $language)))
       LNil (gslt:tuple-list (bag set vec))))
(= (formation:clauses $language $items)
   (formation:for $language $items (gslt:tuple-list (bag set vec))))
; With no alternative representation of a sort, well has just the
; forwarding clause. Fuse it into the input of each inspector. Only
; the command prefix changes. No guest token or binder is rewritten.
(= (formation:direct LNil) LNil)
(= (formation:direct (LCons ($id $body) $more))
   (let* (($tail (formation:direct $more)) ($start "(take (inspect "))
     (if (== $id "inspect") $tail
         (let $method (if (str:starts-with $body $start)
                    (str:concat "(take (well " (str:char-slice $body (str:char-length $start) (str:char-length $body)))
                    $body)
           (LCons ($id $method) $tail)))))
(= (formation:for $language $items $carriers)
   (let* (($rules (gslt:language-terms $language))
          ($index (gslt:index-terms $rules))
          ($worlds (gslt:dedup (formation:worlds $index $items)))
          ($base (formation:universe $worlds (formation:basics)))
          ($declared (gslt:sort-names (gslt:items-of-kind sort $items)))
          ($sorts (formation:sorts $worlds $index $declared 0 $base))
          ($collections (formation:collections $carriers $sorts))
          ($operators (formation:operators $worlds $rules (inhabitant:signature $rules) 0 $collections)))
     (if (and (== $worlds LNil) (== $carriers LNil)) (formation:direct $operators) $operators)))

(= (formation:preamble $language)
   (let* (($terms (gslt:language-terms $language))
          ((Algebras $text) (gslt:carrier-declarations written (gslt:index-terms $terms) $terms "")))
     (str:concat "(step one)\n(native-binder lam)\n" $text)))

(= (gslt:formation-program $language $items)
   (formation:program $language $items (gslt:tuple-list (bag set vec))))
(= (formation:program $language $items $carriers)
   (let* (($request ("request" "(take (formation $s $v)) (make (kind (e. empty) (e. $s) (@ (well (e. empty) (e. $s) (e. $v) (@ (answer formed))))))"))
          ($rows (LCons $request (formation:for $language $items $carriers)))
          ($lines (gslt:step-lines "formation." $rows LNil)))
     (Compiled (gslt:length $lines) 0 (str:concat (formation:preamble $language) (gslt:inference-text $lines)))))
(= (gslt:compile-formations $path $theory $library)
   (case (gslt:read-theory-file $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:program-presentation $name $value () $blocks)
         (((Presentation $lang (gvalue $items $_ $_1 $_2 $_3)) (gslt:formation-program $lang $items))
          ($other $other))))
      ($other (gslt:reply-or-hold $other gslt:compile-formations ($path $theory $library))))))
