; ---- declarations in the representation of the terms ----
; Indexed view of constructor declarations: either a pure immutable
; TermIndex (StrMap + cached flags) or a bracketed space-backed TermIndexRef
; (5-atom handle avoiding query-episode deep-copy of large constructor tables).
!(bind! &gslt-term-index-store (new-space))
!(add-atom &gslt-term-index-store (ref-next 1))

(= (gslt:ref-alloc-id)
   (let* (($found (collapse (match &gslt-term-index-store (ref-next $n) $n)))
          ($cur (if (== $found ()) 1 (car-atom $found)))
          ($next (+ $cur 1))
          ($_r (if (== $found ()) ok (remove-atom &gslt-term-index-store (ref-next $cur))))
          ($_a (add-atom &gslt-term-index-store (ref-next $next))))
     $cur))
(= (gslt:ref-remove-all $items)
   (if (== $items ())
       ok
       (let ($h $t) (decons-atom $items)
         (let $_ (remove-atom &gslt-term-index-store $h)
           (gslt:ref-remove-all $t)))))
(= (gslt:ref-rules-of $id $label)
   (let $res (collapse (match &gslt-term-index-store (ref-entry $id $label $vs) $vs))
     (if (== $res ()) LNil (car-atom $res))))
(= (gslt:ref-all-terms $id)
   (let $res (collapse (match &gslt-term-index-store (ref-terms $id $ts) $ts))
     (if (== $res ()) LNil (car-atom $res))))
(= (gslt:ref-store-bucket $id LNil) ok)
(= (gslt:ref-store-bucket $id (LCons ($k $vs) $rest))
   (let $_ (add-atom &gslt-term-index-store (ref-entry $id $k $vs))
     (gslt:ref-store-bucket $id $rest)))
(= (gslt:ref-store-buckets $id $buckets $i $len)
   (if (>= $i $len) ok
       (let $_ (gslt:ref-store-bucket $id (index-atom $buckets $i))
         (gslt:ref-store-buckets $id $buckets (+ $i 1) $len))))
(= (gslt:non-string-rules LNil) LNil)
(= (gslt:non-string-rules (LCons (grule $l $c $p $a $r) $rs))
   (if (== (get-type $l) String)
       (gslt:non-string-rules $rs)
       (LCons (grule $l $c $p $a $r) (gslt:non-string-rules $rs))))

(= (gslt:term-pairs LNil) LNil)
(= (gslt:term-pairs (LCons (grule $l $c $p $a $r) $rs))
   (LCons ($l (grule $l $c $p $a $r)) (gslt:term-pairs $rs)))
(= (gslt:bare-rules LNil) LNil)
(= (gslt:bare-rules (LCons $rule $rules))
   (if (== (gslt:bare-carrier $rule) none)
       (gslt:bare-rules $rules)
       (LCons $rule (gslt:bare-rules $rules))))
(= (gslt:index-terms $terms)
   (case $terms
     (((TermIndex $map $has $bare $list) (TermIndex $map $has $bare $list))
      ((TermIndexRef $id $has $bare $nonstr $sigs) (TermIndexRef $id $has $bare $nonstr $sigs))
      ($list (TermIndex (gslt:str-map-build (gslt:term-pairs $list))
                        (gslt:has-indexed $list)
                        (gslt:bare-rules $list)
                        $list)))))
(= (gslt:open-term-index-with $terms $sigs)
   (let* (($list (case $terms
                   (((TermIndex $_map $_has $_bare $raw) $raw)
                    ((TermIndexRef $old $_has $_bare $_other $_signatures) (gslt:ref-all-terms $old))
                    ($raw $raw))))
          ($id (gslt:ref-alloc-id))
          ($buckets (gslt:str-map-buckets (gslt:str-map-build (gslt:term-pairs $list))))
          ($_s (gslt:ref-store-buckets $id $buckets 0 (size-atom $buckets)))
          ($_t (add-atom &gslt-term-index-store (ref-terms $id $list))))
     (TermIndexRef $id (gslt:has-indexed $list) (gslt:bare-rules $list) (gslt:non-string-rules $list) $sigs)))
(= (gslt:open-term-index $terms) (gslt:open-term-index-with $terms none))
(= (gslt:close-term-index $idx)
   (case $idx
     (((TermIndexRef $id $_has $_bare $_other $_signatures)
       (let* (($entries (collapse (match &gslt-term-index-store (ref-entry $id $k $vs) (ref-entry $id $k $vs))))
              ($terms (collapse (match &gslt-term-index-store (ref-terms $id $ts) (ref-terms $id $ts))))
              ($_1 (gslt:ref-remove-all $entries))
              ($_2 (gslt:ref-remove-all $terms)))
         ok))
      ($_ ok))))
; Whether every opened index is closed: the store holds only its counter.
(= (gslt:term-indexes-closed)
   (let $kept (collapse (get-atoms &gslt-term-index-store))
     (case $kept ((((ref-next $n)) True) ($other False)))))
(= (gslt:finish-term-index $idx $results)
   (let $_ (gslt:close-term-index $idx)
     (if (== $results ()) (empty) (superpose $results))))

(= (gslt:rules-of-label $label LNil) LNil)
(= (gslt:rules-of-label $label (LCons (grule $l $c $p $a $r) $rs))
   (if (== $l $label) (LCons (grule $l $c $p $a $r) (gslt:rules-of-label $label $rs)) (gslt:rules-of-label $label $rs)))
(= (gslt:rules-of-label $label (TermIndex $map $has $bare $list))
   (if (== (get-type $label) String)
       (gslt:str-map-get $map $label)
       (gslt:rules-of-label $label $list)))
(= (gslt:rules-of-label $label (TermIndexRef $id $has $bare $nonstr $sigs))
   (if (== (get-type $label) String)
       (gslt:ref-rules-of $id $label)
       (gslt:rules-of-label $label $nonstr)))

; Several ranks of one spelling can occur in an open signature. Only
; compare the result type with the fields of the same constructor.
(= (gslt:rules-at-rank $terms $label $args)
   (let $matches (gslt:rules-of-label $label $terms)
     (case $matches
       (((LCons $first (LCons $second $more)) (gslt:with-rank (gslt:length $args) $matches))
        ($single $single)))))
(= (gslt:with-rank $n LNil) LNil)
(= (gslt:with-rank $n (LCons $rule $more))
   (let $rest (gslt:with-rank $n $more)
     (if (== (gslt:length (gslt:rule-params $rule)) $n) (LCons $rule $rest) $rest)))

; the rule of a label
(= (gslt:rule-of $label LNil) none)
(= (gslt:rule-of $label (LCons (grule $l $c $p $a $r) $rs))
   (if (== $l $label) (some (grule $l $c $p $a $r)) (gslt:rule-of $label $rs)))
(= (gslt:rule-of $label (TermIndex $map $has $bare $list))
   (case (gslt:rules-of-label $label (TermIndex $map $has $bare $list))
     (((LCons $rule $_) (some $rule))
      (LNil none))))
(= (gslt:rule-of $label (TermIndexRef $id $has $bare $nonstr $sigs))
   (case (gslt:rules-of-label $label (TermIndexRef $id $has $bare $nonstr $sigs))
     (((LCons $rule $_) (some $rule))
      (LNil none))))
; the parameters of a bare collection rule: [simple _ (collection kind element)]
(= (gslt:bare-carrier (grule $l $c $p $a wrapped)) none)
(= (gslt:bare-carrier (grule $l $c $p $a bare))
   (case $p (((LCons (psimple $n (tcoll $k $e)) LNil) (some ($k $e))) ($other none))))
; A collection is either the structural value of its own sort or an
; operation applied to that value. Keep the declaration until rendering.
; A literal at a known result sort may have several such formations.
(= (gslt:choose-formation LNil) (empty))
(= (gslt:choose-formation (LCons $only LNil)) $only)
(= (gslt:choose-formation (LCons $first (LCons $second $rest)))
   (superpose ($first (gslt:choose-formation (LCons $second $rest)))))

(= (gslt:collection-operations $kind $expected LNil) LNil)
(= (gslt:collection-operations $kind $expected (LCons $rule $rules))
   (let $tail (gslt:collection-operations $kind $expected $rules)
     (case (gslt:bare-carrier $rule)
       (((some ($kind $element))
         (if (or (== $expected none) (== $expected (some (tbase (gslt:rule-category $rule)))))
             (LCons (Operation (gslt:rule-label $rule) $element) $tail) $tail))
        ($other $tail)))))
(= (gslt:collection-operations $kind $expected (TermIndex $map $has $bare $list))
   (gslt:collection-operations $kind $expected $bare))
(= (gslt:collection-operations $kind $expected (TermIndexRef $id $has $bare $nonstr $sigs))
   (gslt:collection-operations $kind $expected $bare))

(= (gslt:collection-roles $terms $kind $expected)
   (case $expected
     (((some (tcoll $kind $element)) (LCons (Structural $element) LNil))
      ((some (tbase $category)) (gslt:collection-operations $kind $expected $terms))
      (none (LCons Unsorted (gslt:collection-operations $kind none $terms)))
      ($other LNil))))

(= (gslt:role-element (Structural $element)) (some $element))
(= (gslt:role-element (Operation $label $element)) (some $element))
(= (gslt:role-element (Competing $type $names)) none)
(= (gslt:role-element Unsorted) none)

(= (gslt:at-role (Operation $label $element) $value) (apply $label (LCons $value LNil)))
(= (gslt:at-role (Structural $element) $value) $value)
(= (gslt:at-role (Competing (some (tbase $category)) $names) $_)
   (gslt:bad "ambiguous collection literal" ($category $names)))
(= (gslt:at-role Unsorted $value) $value)

; Reading the source never selects a declaration by order. Compiling a
; use visits every available reading. An already named application has
; a structural parameter, so it cannot acquire another operation there.
(= (gslt:collection-role notation $terms $kind $expected)
   (case $expected
     (((some $type)
       (case (gslt:collection-sort $terms $kind $type)
         (((some ($actual $e)) (Structural $e)) (none Unsorted))))
      (none Unsorted))))
(= (gslt:collection-role select $terms $kind $expected)
   (gslt:choose-formation (gslt:collection-roles $terms $kind $expected)))

; Explain a missing implicit operation using the expected type of the
; actual field. A raw collection field never needs an operation.
(= (literal:competing $sort $kind LNil) LNil)
(= (literal:competing $sort $kind (LCons ($name $mode) $more))
   (let $rest (literal:competing $sort $kind $more)
     (if (== $mode (named $sort $kind)) (LCons $name $rest) $rest)))
(= (gslt:collection-role (diagnose $owners) $terms $kind $expected)
   (let $names (literal:competing $expected $kind $owners)
     (case $names
       (((LCons $_ (LCons $_2 $_3)) (Competing $expected $names))
        ($_4 (gslt:collection-role notation $terms $kind $expected))))))
