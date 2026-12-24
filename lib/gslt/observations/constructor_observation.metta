; The key of a constructor includes its arity. There are two uses for
; the same calculation. An upper bound on the possible successor keys
; proves exclusion. A matching lower bound gives an exact quotient for
; observing branching. Both leave the concrete rules and terms in place.
(= (heads:signature LNil $heads) True)
(= (heads:signature (LCons (grule $f $sort $params $algebra $repr) $rest) $heads)
   (and (and (== $algebra none) (heads:plain-parameters $params))
        (and (not (gslt:member $f $heads)) (heads:signature $rest (LCons $f $heads)))))

(= (heads:plain-type $t)
   (case $t
     (((tbase $name) True)
      ((tarrow $a $b) (and (heads:plain-type $a) (heads:plain-type $b)))
      ($other False))))
(= (heads:plain-parameters LNil) True)
(= (heads:plain-parameters (LCons $p $ps))
   (and (heads:plain-type (gslt:param-type $p)) (heads:plain-parameters $ps)))

(= (heads:linear LNil $names) True)
(= (heads:linear (LCons $x $xs) $names)
   (case $x
     (((fvar $name) (if (gslt:member $name $names) False (heads:linear $xs (LCons $name $names))))
      ($else False))))

(= (heads:key $name $args) (head $name (gslt:length $args)))
(= (heads:outer (point $sort $term))
   (if (== (get-metatype $term) Expression)
       (let ($name $args) (decons-atom $term)
         (heads:key $name (gslt:tuple-list $args)))
       none))

; The two lists are an upper and a lower bound on possible moves.
; A more specific rule is harmless when its result is already covered.
(= (heads:limits $mode LNil $key $may $must)
   (if (or (== $mode upper) (gslt:all-member $may $must)) (Ok (gslt:dedup $may)) none))
(= (heads:limits $mode (LCons (rewrite $name $ctx $ps $lhs $rhs $binding) $rest) $key $may $must)
   (case $lhs
     (((apply $f $xs)
       (if (gslt:same $key (heads:key $f $xs))
           (case (Pair $binding $rhs)
             (((Pair none (apply $g $ys))
               (let $next (heads:key $g $ys)
                 (heads:limits $mode $rest $key (LCons $next $may)
                   (if (and (== $ps LNil) (heads:linear $xs LNil)) (LCons $next $must) $must))))
              ($other none)))
           (heads:limits $mode $rest $key $may $must)))
      ($other none))))

; For exclusion it suffices to keep both ends of each possible
; equation on the same side. For comparison every key must be stable.
(= (heads:aliases LNil $key $out) (Ok (gslt:dedup $out)))
(= (heads:aliases (LCons $equation $rest) $key $out)
   (case $equation
     (((equation $name $ctx $ps (apply $f $xs) (apply $g $ys) none)
       (let* (($a (heads:key $f $xs)) ($b (heads:key $g $ys)))
         (heads:aliases $rest $key
           (if (gslt:same $a $key) (LCons $b $out) (if (gslt:same $b $key) (LCons $a $out) $out)))))
      ($other none))))

(= (heads:neighbors $mode $rules $equations $key)
   (case (heads:limits $mode $rules $key LNil LNil)
     (((Ok $next) (if (== $mode upper) (heads:aliases $equations $key $next) (Ok $next)))
      ($unknown none))))

(= (heads:closure $mode $rules $eqs LNil $seen $table) (Ok $seen $table))
(= (heads:closure $mode $rules $eqs (LCons $key $todo) $seen $table)
   (if (gslt:member $key $seen) (heads:closure $mode $rules $eqs $todo $seen $table)
       (case (heads:neighbors $mode $rules $eqs $key)
         (((Ok $next) (heads:closure $mode $rules $eqs (gslt:append $todo $next) (LCons $key $seen)
                        (LCons ($key $next) $table)))
          ($bad none)))))

; An equation in a proper subterm cannot change the outside operation.
; At the root, compare its two possible observations in both directions.
(= (heads:visible $keys $a) (if (gslt:member $a $keys) (some $a) none))
(= (heads:invariant LNil $keys) True)
(= (heads:invariant (LCons $equation $rest) $keys)
   (case $equation
     (((equation $name $ctx $ps (apply $f $xs) (apply $g $ys) none)
       (and (gslt:same (heads:visible $keys (heads:key $f $xs)) (heads:visible $keys (heads:key $g $ys)))
            (heads:invariant $rest $keys)))
      ($other False))))

(= (heads:analyze $mode (language $name $types $terms $equations $rules) $keys)
   (if (heads:signature $terms LNil)
       (case (heads:closure $mode $rules $equations $keys LNil LNil)
         (((Ok $nodes $table)
           (if (or (== $mode upper) (heads:invariant $equations $nodes)) (Ok $nodes $table) none))
          ($unknown none)))
       none))

; Without rewrites or equations every formed point has the same empty
; set of successors, whatever the dependencies between its fields.
(= (heads:project $lang $keys)
   (case $lang
     (((language $_ $_2 $_3 LNil LNil) (heads:closure exact LNil LNil $keys LNil LNil))
      ($other (heads:analyze exact $lang $keys)))))

; A local invariant excludes a path even if some of the premises of
; the possible moves are undecided. The check never adds a move.
(= (heads:separate $lang $left $right)
   (let* (($a (heads:outer (point none $left)))
          ($b (heads:outer (point none $right))))
     (if (or (or (== $a none) (== $b none)) (gslt:same $a $b)) none
         (case (heads:analyze upper $lang (LCons $a LNil))
           (((Ok $keys $table)
             (if (gslt:member $b $keys) none (closed (gslt:list-to-tuple $keys))))
            ($other none))))))

; Replay checks the supplied invariant directly. A larger closed
; region is acceptable if it still separates the two endpoints.
(= (heads:closed $rules $eqs $keys LNil) True)
(= (heads:closed $rules $eqs $keys (LCons $key $rest))
   (case (heads:neighbors upper $rules $eqs $key)
     (((Ok $may) (and (gslt:all-member $may $keys) (heads:closed $rules $eqs $keys $rest)))
      ($other False))))

(= (heads:check (language $name $types $terms $equations $rules) $left $right $keys)
   (let* (($a (heads:outer (point none $left)))
          ($b (heads:outer (point none $right))))
     (and (and (not (== $a none)) (not (== $b none)))
       (and (and (gslt:member $a $keys) (not (gslt:member $b $keys)))
         (and (heads:signature $terms LNil) (heads:closed $rules $equations $keys $keys))))))
