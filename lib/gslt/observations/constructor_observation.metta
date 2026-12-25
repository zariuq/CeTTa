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

; The outer constructor of a side of a rule or equation. A parameter,
; alone or applied as in ?p[x], can become any term.
(= (heads:fixed $term)
   (case $term
     (((apply $f $xs) (if (== (get-type $f) String) (heads:key $f $xs) none))
      ($other none))))

; A rule fires at every term with its constructor if its left side
; asks for nothing else and each further parameter has a value: what
; the left side binds at the same type, or a declared constant.
(= (heads:always $terms $ctx $xs $rhs)
   (let $left (gslt:names-list $xs)
     (and (heads:linear $xs LNil)
          (and (gslt:all-member (gslt:names $rhs) (gslt:append $left (gslt:context-names $ctx)))
               (heads:valued $terms $ctx $left $ctx)))))
(= (heads:valued $terms $ctx $left LNil) True)
(= (heads:valued $terms $ctx $left (LCons ($name $type) $rest))
   (and (or (gslt:member $name $left)
            (or (heads:bound-at $type $ctx $left) (gslt:constant-sort $type $terms)))
        (heads:valued $terms $ctx $left $rest)))
(= (heads:bound-at $type $ctx LNil) False)
(= (heads:bound-at $type $ctx (LCons $name $rest))
   (or (== (gslt:lookup-type $ctx $name) (some $type)) (heads:bound-at $type $ctx $rest)))

; The two lists are an upper and a lower bound on possible moves.
; A more specific rule is harmless when its result is already covered.
; The bound from below knows the constructors: its mode is (exact TERMS).
(= (heads:limits $mode LNil $key $may $must)
   (if (or (== $mode upper) (gslt:all-member $may $must)) (Ok (gslt:dedup $may)) none))
(= (heads:limits $mode (LCons (rewrite $name $ctx $ps $lhs $rhs $binding) $rest) $key $may $must)
   (case (heads:fixed $lhs)
     ((none none)
      ($from
       (if (gslt:same $key $from)
           (case (Pair $binding (heads:fixed $rhs))
             (((Pair none (head $g $n))
               (let (apply $f $xs) $lhs
                 (heads:limits $mode $rest $key (LCons (head $g $n) $may)
                   (case $mode
                     (((exact $terms)
                       (if (and (== $ps LNil) (heads:always $terms $ctx $xs $rhs)) (LCons (head $g $n) $must) $must))
                      ($_ $must))))))
              ($other none)))
           (heads:limits $mode $rest $key $may $must))))))

; For exclusion it suffices to keep both ends of each possible
; equation on the same side. For comparison every key must be stable.
(= (heads:aliases LNil $key $out) (Ok (gslt:dedup $out)))
(= (heads:aliases (LCons $equation $rest) $key $out)
   (case (heads:sides $equation)
     (((pair $a $b)
       (heads:aliases $rest $key
         (if (gslt:same $a $key) (LCons $b $out) (if (gslt:same $b $key) (LCons $a $out) $out))))
      ($other none))))
(= (heads:sides (equation $name $ctx $ps $left $right $binding))
   (let* (($a (heads:fixed $left)) ($b (heads:fixed $right)))
     (if (and (== $binding none) (and (not (== $a none)) (not (== $b none)))) (pair $a $b) none)))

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
   (case (heads:sides $equation)
     (((pair $a $b)
       (and (gslt:same (heads:visible $keys $a) (heads:visible $keys $b))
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
     (((language $_ $_2 $terms LNil LNil) (heads:closure (exact $terms) LNil LNil $keys LNil LNil))
      ((language $_3 $_4 $constructors $_5 $_6) (heads:analyze (exact $constructors) $lang $keys)))))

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
