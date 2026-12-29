; A traversal order for ordinary positive requests. Reorder only a
; family of alternatives for the same goal. Prefer facts, then
; constructor patterns and repeated parameters. First-answer and
; negative search have their own dispatchers and are left unchanged.

(= (proof-order:fields $mark LNil $n $names) (Shape $n $names))
(= (proof-order:fields $mark (LCons $x $xs) $n $names)
   (let (Shape $m $seen) (proof-order:score $mark $x $n $names)
     (proof-order:fields $mark $xs $m $seen)))
(= (proof-order:score $mark $value $n $names)
   (if (== (get-metatype $value) Expression)
       (proof-order:fields $mark (gslt:tuple-list $value) $n $names)
       (if (== (get-type $value) String) (Shape (+ 1 $n) $names)
           (if (str:starts-with (repr $value) $mark)
               (if (gslt:member $value $names) (Shape (+ $n 1) $names) (Shape $n (LCons $value $names)))
               (Shape $n $names)))))

(= (proof-order:rank $strategy $mark $mode $goal $text)
   (let $head (image:head $goal)
     (if (== $head none) (Fixed $text)
         (let* (((Shape $n $_names) (proof-order:score $mark $goal 0 LNil))
                ($fact (not (or (price:has $text "(@ (under ") (price:has $text "(@ (goal "))))
                ($pointed (and $strategy (and (price:has $text "(tell (= ") (price:has $text "(@ (join-at "))))
                ($level (if $fact 2 (if $pointed 1 0)))
                ; In an open premise a simpler axiom can bind a smaller
                ; witness. For recursive rules use the more specific head.
                ($shape (if (and $strategy $fact) (- 0 $n) $n))
                ($compare (and $strategy (price:has $text "(@ (convert "))))
           (Alternative (Family $mode $head) $level (+ (* 2 $shape) (if $compare 1 0)) $text)))))
(= (proof-order:row $strategy $mark $term)
   (let $text (image:raw $term)
     (if (== (image:head $term) transform)
         (case (index-atom $term 3)
           (((image:node take (image:node goal $request $_))
             (proof-order:rank $strategy $mark goal $request $text))
            ((image:node take (image:node under (image:node $binder $body) $_k))
             (proof-order:rank $strategy $mark under $body $text))
            ((image:node take (image:node exchange $_s (image:node $_e $x) $_k))
             (if $strategy
                 (let* (($head (image:head $x))
                        ($root (and (== (get-type $head) String) (price:has $text "(make (* "))))
                   (Alternative exchange (if $root 1 0) 0 $text))
                 (Fixed $text)))
            ($other (Fixed $text))))
         (Fixed $text))))

(= (proof-order:better $a $score $b $other)
   (if (== $a $b) (> $score $other) (> $a $b)))
; Exchange two occurrences only at slots of the same family. Other
; declarations and support operations do not change positions.
(= (proof-order:choose $row LNil) (Chosen $row LNil))
(= (proof-order:choose (Alternative $family $fact $n $text) (LCons $first $more))
   (let* (($row (Alternative $family $fact $n $text))
          ($same (case $first
                  (((Alternative $other $plain $m $line) (== $family $other))
                   ($_ False)))))
     (if $same
         (let (Alternative $group $base $k $body) $first
           (if (proof-order:better $base $k $fact $n)
               (Chosen $first (proof-order:insert $row $more))
               (Chosen $row (LCons $first $more))))
         (let (Chosen $best $tail) (proof-order:choose $row $more)
           (Chosen $best (LCons $first $tail))))))
(= (proof-order:insert (Fixed $text) $rest) (LCons (Fixed $text) $rest))
(= (proof-order:insert (Alternative $family $fact $n $text) $rest)
   (let (Chosen $best $tail) (proof-order:choose (Alternative $family $fact $n $text) $rest)
     (LCons $best $tail)))
(= (proof-order:sort $strategy $mark LNil) LNil)
(= (proof-order:sort $strategy $mark (LCons $first $more))
   (proof-order:insert (proof-order:row $strategy $mark $first) (proof-order:sort $strategy $mark $more)))
(= (proof-order:text (Fixed $text)) $text)
(= (proof-order:text (Alternative $_ $_1 $_2 $text)) $text)

(= (proof-order:arrange $strategy $mark $terms)
   (let* (($rows (gslt:list-to-tuple (proof-order:sort $strategy $mark $terms)))
          ($body (str:join "\n" (map-atom $rows $row (proof-order:text $row)))))
     (str:concat (image:replace $body $mark "$") "\n")))

(= (gslt:specific-first (Compiled $rules $frames $text))
   (let* (($mark (image:unused $text "parameter_"))
          ($terms (gslt:tuple-list (image:read $text $mark))))
     (Compiled $rules $frames (proof-order:arrange False $mark $terms))))

; A positive query comparing two terms can try one exchange at the
; requested right endpoint. Its continuation still checks the exact
; left endpoint. The same choice immediately before a single premise
; gives that premise a known operand. Both orders demand the premise
; and the exchange. This uses symmetry of the exchange service.
; Leave every original continuation and every longer path available.
; Search images are for finding and replaying witnesses, never for
; pricing, counting, negative observations or rank boundaries.
(= (proof-order:comparison LNil) none)
(= (proof-order:comparison (LCons $term $more))
   (case $term
     (((image:node transform $_site
         (image:node take (image:node convert $s $p $k))
         (image:node make (image:node exchange (image:node $_e $s) $p
           (image:node $_q (image:node @ (image:node convert $s $_result $k))))))
       (some (image:raw $term)))
      ($other (proof-order:comparison $more)))))

(= (gslt:witness-order (Compiled $rules $frames $text))
   (let* (($mark (image:unused $text "parameter_"))
          ($terms (gslt:tuple-list (image:read $text $mark)))
          ($service (proof-order:comparison $terms))
          ($ordered (proof-order:arrange True $mark $terms)))
     (case $service
       ((none (Search $rules $frames $ordered))
        ((some $advance)
         (let* (($name (image:unused $text "witness.exchange"))
                ($label (repr $name))
                ($offer (gslt:format "(transform {} (take (convert $s $p (v. (@ (return-values $q v $k))))) (make (exchange (e. $s) $q (v. (@ (return-values $p v $k))))))" $label))
                ($next (image:replace $advance $mark "$"))
                ($later (image:replace $ordered $next (gslt:format "{}\n{}" $offer $next)))
                ($early (str:concat $name ".before"))
                ($call (if (price:has $text "(take (under ") "under" "goal"))
                ($prior (gslt:format "(transform {} (take ({} $claim (@ (convert $s $p (v. (@ (return-values $q v $k))))))) (make (exchange (e. $s) $q (r. (@ (return-values $p r (@ ({} $claim $k))))))))" (repr $early) $call $call)))
           (Search (+ $rules 2) $frames (gslt:format "{}\n{}" $prior $later))))))))

; For an existential witness only, order the alternatives before
; introducing any proof ports. The guide and full recorder must see
; the same permutation. Keep each occurrence, including duplicates.
; Facts precede positive premises, and a call to a different judgment
; precedes immediate recursion. Break ties by the information in the
; inputs, then by the number of source parameters they leave unknown.

(= (proof-order:inputs LNil) LNil)
(= (proof-order:inputs (LCons (djudgment $j $_ $n $_1) $more))
   (LCons ($j $n) (proof-order:inputs $more)))

(= (proof-order:patterns LNil $n $seen) (Shape $n $seen))
(= (proof-order:patterns (LCons $p $ps) $n $seen)
   (let (Shape $m $names) (proof-order:pattern $p $n $seen)
      (proof-order:patterns $ps $m $names)))
(= (proof-order:pattern $p $n $seen)
   (case $p
     (((fvar $v) (if (gslt:member $v $seen) (Shape (+ $n 1) $seen)
                     (Shape $n (LCons $v $seen))))
      ((apply $op $args)
       (proof-order:patterns $args (if (== (get-type $op) String) (+ $n 1) $n) $seen))
      ((lambda $_ $body) (proof-order:pattern $body $n $seen))
      ($other (Shape $n $seen)))))

(= (proof-order:priority $ports $stride $item $index)
   (case $item
     (((item $_ $_1 (dinference $name $context $ps (judgment $j $args)))
       (let* (((some $inputs) (gslt:lookup-type $ports $j))
              ((Shape $n $seen) (proof-order:patterns (gslt:take $inputs $args) 0 LNil))
              ($fields (gslt:list-to-tuple $context))
              ($unseen (filter-atom $fields ($x $type) (not (gslt:member $x $seen))))
              ($called (gslt:asked-by $ps))
              ($level (if (== $called LNil) 2 (if (gslt:member $j $called) 0 1))))
          (Alternative $j $level (- (* $stride $n) (size-atom $unseen)) $index)))
      ($fixed (Fixed $index)))))

; Sort only addresses. In particular a declaration's telescope, origin,
; binder names, conditions, and lexical scope are never reconstructed.
(= (proof-order:positions LNil) LNil)
(= (proof-order:positions (LCons $x $xs))
   (proof-order:insert $x (proof-order:positions $xs)))
(= (proof-order:witnesses (gvalue $items $exports $origins $collections $bare))
   (let* (($all (gslt:list-to-tuple $items))
          ($ports (proof-order:inputs (gslt:items-of-kind judgment $items)))
          ($max (foldl-atom $all 0 $m $item
                   (case $item
                     (((item $_ $_1 (dinference $_2 $ctx $_3 $_4))
                       (let $size (gslt:length $ctx) (if (> $size $m) $size $m)))
                      ($other $m)))))
          ($count (size-atom $all))
          ($indices (gslt:list-to-tuple (gslt:range-from 0 $count)))
          ($priority (map-atom $indices $i
                       (proof-order:priority $ports (+ $max 1) (index-atom $all $i) $i)))
          ($ordered (gslt:list-to-tuple (proof-order:positions (gslt:tuple-list $priority))))
          ($result (map-atom $ordered $row (let $i (proof-order:text $row) (index-atom $all $i)))))
      (Ok (gvalue (gslt:tuple-list $result) $exports $origins $collections $bare))))

; A guide marks successful returns with just the outer operation.
; Replay the selected word in the paired recorder for the actual proof.
(= (gslt:compile-witness-guide $path $theory $library)
   (gslt:compile-proof-page record-guide proof-order:witnesses $path $theory $library))
(= (gslt:compile-witness-recorder $path $theory $library)
   (gslt:compile-proof-page record-proof proof-order:witnesses $path $theory $library))
