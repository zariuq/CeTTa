; A comparison is different from a request for all presentations.
; For orthogonal constructor rules, two terms are convertible precisely
; when they have a common forward reduct. Search both sides for such
; a meeting, without assuming existence of normal forms. The ordinary
; exchange and conversion relations remain available in either case.
;
; The sufficient syntactic test below is conservative. It uses only
; unconditional left-linear fully extended higher-order patterns on
; a free signature. The full left patterns must be pairwise disjoint.
; Every proper rigid subpattern must be disjoint from *every* root,
; including its own. Treat a bound index as a wildcard when checking
; disjointness. This can only hide a possible optimization.

(= (join:pattern $scope (token $word))
   (if (and (str:starts-with $word "$") (not (== $scope LNil))) opaque any))
(= (join:pattern $scope (form $items))
   (case $items
     (((LCons (token "@apply") (LCons (token $f) $args))
       (if (and (str:starts-with $f "$")
                (and (== (gslt:length $scope) (gslt:length $args))
                     (conversion:arguments $scope $args))) any opaque))
      ((LCons (token $head) $args)
       (if (str:starts-with $head "\"")
           (Node $head (join:fields $scope $args))
           (if (str:ends-with $head ".")
               (let $name (str:char-slice $head 0 (- (str:char-length $head) 1))
                 (Node binder (join:fields (LCons $name $scope) $args)))
               opaque)))
      ($other opaque))))
(= (join:fields $scope LNil) LNil)
(= (join:fields $scope (LCons $x $xs))
   (LCons (join:pattern $scope $x) (join:fields $scope $xs)))

(= (join:clash $left $right)
   (case (Pair $left $right)
     (((Pair (Node $a $xs) (Node $b $ys))
       (if (== $a $b) (join:fields-clash $xs $ys) True))
      ($open False))))
(= (join:fields-clash LNil $ys) (not (== $ys LNil)))
(= (join:fields-clash (LCons $x $xs) LNil) True)
(= (join:fields-clash (LCons $x $xs) (LCons $y $ys))
   (if (join:clash $x $y) True (join:fields-clash $xs $ys)))
(= (join:apart $pattern LNil) True)
(= (join:apart $pattern (LCons $head $more))
   (if (join:clash $pattern $head) (join:apart $pattern $more) False))
(= (join:proper $roots LNil) True)
(= (join:proper $roots (LCons $part $more))
   (case $part
     ((any (join:proper $roots $more))
      ((Node $_ $ps) (if (join:apart $part $roots) (join:proper $roots (gslt:append $ps $more)) False))
      ($bad False))))
(= (join:orthogonal $roots LNil) True)
(= (join:orthogonal $roots (LCons $pattern $more))
   (case $pattern
     (((Node $head $ps)
       (if (and (not (== $head binder)) (join:apart $pattern $more))
           (if (join:proper $roots $ps) (join:orthogonal $roots $more) False) False))
      ($bad False))))

(= (join:patterns LNil) LNil)
(= (join:patterns (LCons (EquationInstance $sort $views $a $b $guards $schema) $more))
   (let* (($xs (branch:parameters (gslt:step-tokens $a LNil)))
          ($ys (branch:parameters (gslt:step-tokens $b LNil)))
          ($fixed (case $sort (((tbase $name) (== (get-type $name) String)) ($_ False)))))
     (if (and $fixed (and (== $guards LNil)
                         (and (== $xs (gslt:dedup $xs)) (gslt:all-member $ys $xs))))
         (LCons (join:pattern LNil $a) (join:patterns $more))
         (LCons opaque LNil))))
(= (join:read $lang LNil) (some LNil))
(= (join:read $lang (LCons $law $more))
   (case (gslt:law-readings $lang LNil $law)
     (((Alternatives (LCons $rule $rules) LNil)
       (case (join:read $lang $more)
         (((some $tail) (some (LCons $rule (gslt:append $rules $tail))))
          (none none))))
      ($other none))))

; Emit the *same* root instantiations and constructor traversal used by
; exchange, restricted to the forward direction. No language keywords
; or constructor names determine admission.
(= (join:roots $lang $prefix $codes LNil) LNil)
(= (join:roots $lang $prefix $codes (LCons (EquationInstance $sort $_ $left $right $ps $rule) $more))
   (let* (((rewrite $name $_1 $_2 $_3 $_4 $_5) $rule)
          ($services (Services none (Requests equational none) LNil $prefix "contract"))
          ($id (gslt:format "{}{}.{}" $prefix (gslt:length $more) $name))
          ($instance (conversion:orient $codes (gslt:type-tree LNil $sort) $left $right $ps $rule)))
     (LCons (token (gslt:focus-root $lang $services $id $instance)) (join:roots $lang $prefix $codes $more))))
(= (join:aliases LNil $rest) $rest)
(= (join:aliases (LCons $sort $more) $rest)
   (LCons ((gslt:format "box.{}" (gslt:length $more)) (conversion:alias "contract " $sort))
     (join:aliases $more $rest)))
(= (join:lines $lang $terms $items $instances)
   (let* (($prefix (gslt:local-prefix "join." (gslt:transform-rule-names $items)))
          ($codes (inhabitant:constant-sorts $terms $items))
          ($call (Traversal "contract"))
          ($open (conversion:binders (Ambient $call $call LNil)))
          ($under (join:aliases $codes (conversion:contexts $call $codes $terms $open)))
          ($roots (join:roots $lang $prefix $codes $instances))
          ($steps (gslt:tuple-list (
            ("meet" "(take (join-at $s $x $y $k)) (tell (= $x $y)) (make (* $k))")
            ("left" "(take (join-at $s $x $y $k)) (make (contract $s $x (v. (@ (join-at $s v $y $k)))))")
            ("right" "(take (join-at $s $x $y $k)) (make (contract $s $y (v. (@ (join-at $s $x v $k)))))")
          ))))
     (gslt:step-lines $prefix (gslt:append $steps $under) $roots)))

(= (join:eligible $lang $terms $items $laws)
   (case (join:read $lang $laws)
     (((some (LCons $first $more))
       (let* (($instances (LCons $first $more)) ($patterns (join:patterns $instances)))
         (if (join:orthogonal $patterns $patterns)
             (join:lines $lang $terms $items $instances) LNil)))
      ($other LNil))))
(= (gslt:has-claim LNil) False)
(= (gslt:has-claim (LCons $premise $rest))
   (case $premise
     (((proving "=" $a $b $l $r) True)
      ((opening $hint $type $body) (gslt:has-claim (gslt:append $body $rest)))
      ((assuming $fact $body) (gslt:has-claim (gslt:append $body $rest)))
      ($other (gslt:has-claim $rest)))))
(= (join:used LNil) False)
(= (join:used (LCons (dinference $_ $_1 $ps $_2) $more))
   (if (gslt:has-claim $ps) True (join:used $more)))

(= (join:plan $lang $terms $items $laws $layer $carrier $queries)
   (if (or $carrier (or (not (== $layer none)) (not (== (conversion:partition $items) LNil)))) LNil
       (if (join:used $queries) (join:eligible $lang $terms $items $laws) LNil)))
