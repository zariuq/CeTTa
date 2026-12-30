; Generic space-program recognizer, rule derivation, and plain multiset Transform emitter.
; Operates purely on the parsed language presentation without naming any language,
; sort, or constructor.

; ---- small list and string helpers ----

(= (space-program:is-nil LNil) True)
(= (space-program:is-nil (LCons $h $t)) False)

(= (space-program:count-name $x LNil) 0)
(= (space-program:count-name $x (LCons $y $ys))
   (let $rest (space-program:count-name $x $ys)
     (if (== (Key $x) (Key $y)) (+ 1 $rest) $rest)))

(= (space-program:join-space LNil) "")
(= (space-program:join-space (LCons $x LNil)) $x)
(= (space-program:join-space (LCons $x (LCons $y $ys)))
   (let $tail (space-program:join-space (LCons $y $ys))
     (str:concat $x (str:concat " " $tail))))

(= (space-program:join-lines LNil) "")
(= (space-program:join-lines (LCons $x LNil)) $x)
(= (space-program:join-lines (LCons $x (LCons $y $ys)))
   (let $tail (space-program:join-lines (LCons $y $ys))
     (str:concat $x (str:concat "\n" $tail))))

(= (space-program:wrap-parens $inner)
   (str:concat "(" (str:concat $inner ")")))

(= (space-program:format-call $head LNil) (space-program:wrap-parens $head))
(= (space-program:format-call $head (LCons $a $as))
   (let $joined (space-program:join-space (LCons $a $as))
     (space-program:wrap-parens (str:concat $head (str:concat " " $joined)))))

; A source constructor must remain data even when its label is syntax in
; Transform or the name of a binder that this translation introduces.
; String heads are disjoint from symbols, including under substitution.
(= (space-program:label $name)
   (if (if (== $name "") True (not (gslt:display-name $name)))
       (repr $name)
       (if (or (if (str:is-initial-in lower $name) (space-program:reserved $name) False)
               (if (and (str:starts-with $name "x") (> (str:char-length $name) 1))
                   (str:is-all-in digit (str:char-slice $name 1 (str:char-length $name)))
                   False))
           (repr $name)
           $name)))

; A carrier may also begin a top-level input, where a command would run.
(= (space-program:reserved $name)
   (case $name
     (("await" True) ("whenever" True) ("clauses" True) ("lam" True)
      ("bag" True) ("set" True) ("vec" True)
      ("arguments" True) ("sequent" True) ("given" True)
      ("transform" True) ("transforms" True) ("rewrite" True) ("equation" True)
      ("step" True) ("ask" True) ("matches" True) ("backend" True) ("observe" True)
      ("schedule" True) ("budget" True) ("region" True) ("halt" True) ("put" True)
      ("space" True) ("theory" True) ("policy" True) ("queries" True)
      ("derive" True) ("query" True) ("mode" True) ("compute" True)
      ("infer" True) ("admit" True) ("lemma" True) ("parameter" True)
      ("collection" True) ("signature" True) ("family" True) ("telescope" True)
      ("context" True) ("congruence" True) ("canonical" True) ("under" True)
      ("presentations" True) ("prove" True) ("compatible" True)
      ("successors" True) ("outgoing" True) ("derivations" True) ("reachable" True)
      ($other False))))

(= (space-program:constructor $name $args)
   (space-program:format-call (space-program:label $name) $args))

(= (space-program:var-token $name) (str:concat "$" $name))

; ---- constructor and sort inspection ----

(= (space-program:ctor-category $terms $label)
   (case (gslt:find-rule $label $terms)
     (((some (grule $l $cat $ps $alg $rep)) (some $cat))
      ($miss none))))

(= (space-program:is-nullary-of $terms $label $cat)
   (case (gslt:find-rule $label $terms)
     (((some (grule $l $c LNil $alg $rep)) (== (Key $c) (Key $cat)))
      ($miss False))))

(= (space-program:type-base-names $type)
   (case $type
     (((tbase $s) (if (== (get-type $s) String) (LCons $s LNil) LNil))
      ((tcoll $k $elem) (space-program:type-base-names $elem))
      ((tarrow $d $c) (gslt:append (space-program:type-base-names $d) (space-program:type-base-names $c)))
      ((tpi $n $d $c) (gslt:append (space-program:type-base-names $d) (space-program:type-base-names $c)))
      ((tmulti $b) (space-program:type-base-names $b))
      ($other LNil))))

(= (space-program:param-base-names $param)
   (case $param
     (((psimple $n $t) (space-program:type-base-names $t))
      ((pabs $o $n $t) (space-program:type-base-names $t))
      ((pmulti $ns $n $t) (space-program:type-base-names $t))
      ($other LNil))))

(= (space-program:params-base-names LNil) LNil)
(= (space-program:params-base-names (LCons $p $ps))
   (gslt:append (space-program:param-base-names $p) (space-program:params-base-names $ps)))

(= (space-program:reach-step-terms LNil $reached) LNil)
(= (space-program:reach-step-terms (LCons (grule $l $cat $ps $alg $rep) $rest) $reached)
   (let $tail (space-program:reach-step-terms $rest $reached)
     (if (gslt:member $cat $reached)
         (gslt:append (space-program:params-base-names $ps) $tail)
         $tail)))

(= (space-program:reaches-iter $terms $n $reached)
   (if (<= $n 0)
       $reached
       (let* (($added (space-program:reach-step-terms $terms $reached))
              ($next (gslt:dedup (gslt:append $reached $added))))
         (space-program:reaches-iter $terms (- $n 1) $next))))

(= (space-program:reaches $terms $sort)
   (let $steps (+ (gslt:length $terms) 1)
     (space-program:reaches-iter $terms $steps (LCons $sort LNil))))

; ---- space bag detection ----

(= (space-program:homogeneous-bag-of $terms $rule)
   (case $rule
     (((grule $label $cat (LCons (psimple $pn (tcoll bag (tbase $elem))) LNil)
              (algebra True (some $unit)) bare)
       (if (and (== (Key $elem) (Key $cat)) (space-program:is-nullary-of $terms $unit $cat))
           (some (SpaceBag homogeneous $cat $cat $label (some $unit)))
           none))
      ((grule $label $cat (LCons (psimple $pn (tcoll bag (tbase $elem))) LNil)
              (algebra true (some $unit)) bare)
       (if (and (== (Key $elem) (Key $cat)) (space-program:is-nullary-of $terms $unit $cat))
           (some (SpaceBag homogeneous $cat $cat $label (some $unit)))
           none))
      ($other none))))

(= (space-program:flat-bag-unit $terms $cat $alg)
   (case $alg
     ((none (some none))
      ((algebra False (some $u))
       (if (space-program:is-nullary-of $terms $u $cat) (some (some $u)) none))
      ((algebra false (some $u))
       (if (space-program:is-nullary-of $terms $u $cat) (some (some $u)) none))
      ((algebra False none) (some none))
      ((algebra false none) (some none))
      ($other none))))

(= (space-program:flat-bag-of $terms $rule)
   (case $rule
     (((grule $label $cat (LCons (psimple $pn (tcoll bag (tbase $elem))) LNil) $alg bare)
       (if (and (not (== (Key $elem) (Key $cat)))
                (not (gslt:member $cat (space-program:reaches $terms $elem))))
           (case (space-program:flat-bag-unit $terms $cat $alg)
             (((some $unitOpt) (some (SpaceBag flat $cat $elem $label $unitOpt)))
              (none none)))
           none))
      ($other none))))

(= (space-program:is-algebra-some $alg)
   (case $alg
     ((none False)
      ($other True))))

(= (space-program:is-bare-bag-params $params $rep)
   (if (== (Key $rep) (Key bare))
       (case $params
         (((LCons (psimple $pn (tcoll bag $elem)) LNil) True)
          ($other False)))
       False))

(= (space-program:other-collection $bagSort $bag LNil) none)
(= (space-program:other-collection $bagSort $bag (LCons (grule $l $cat $ps $alg $rep) $rest))
   (if (and (== (Key $cat) (Key $bagSort))
       (and (not (== (Key $l) (Key $bag)))
            (or (space-program:is-algebra-some $alg) (space-program:is-bare-bag-params $ps $rep))))
       (some $l)
       (space-program:other-collection $bagSort $bag $rest)))

(= (space-program:type-collection-free $ty)
   (case $ty
     (((tbase $s) True)
      ((tcoll $k $elem) False)
      ((tarrow $d $c) (and (space-program:type-collection-free $d) (space-program:type-collection-free $c)))
      ((tpi $n $d $c) (and (space-program:type-collection-free $d) (space-program:type-collection-free $c)))
      ((tmulti $b) (space-program:type-collection-free $b))
      ($other True))))

(= (space-program:param-collection-free $param)
   (case $param
     (((psimple $n $t) (space-program:type-collection-free $t))
      ((pabs $o $n $t) (space-program:type-collection-free $t))
      ((pmulti $ns $n $t) (space-program:type-collection-free $t))
      ($other True))))

(= (space-program:params-collection-free LNil) True)
(= (space-program:params-collection-free (LCons $p $ps))
   (if (space-program:param-collection-free $p) (space-program:params-collection-free $ps) False))

(= (space-program:only-composition $bag LNil) none)
(= (space-program:only-composition $bag (LCons (grule $l $cat $ps $alg $rep) $rest))
   (if (or (== (Key $l) (Key $bag)) (space-program:params-collection-free $ps))
       (space-program:only-composition $bag $rest)
       (some $l)))

(= (space-program:collect-homogeneous-bags $all LNil) LNil)
(= (space-program:collect-homogeneous-bags $all (LCons $r $rs))
   (let $tail (space-program:collect-homogeneous-bags $all $rs)
     (case (space-program:homogeneous-bag-of $all $r)
       (((some $b) (LCons $b $tail))
        (none $tail)))))

(= (space-program:collect-flat-bags $all LNil) LNil)
(= (space-program:collect-flat-bags $all (LCons $r $rs))
   (let $tail (space-program:collect-flat-bags $all $rs)
     (case (space-program:flat-bag-of $all $r)
       (((some $b) (LCons $b $tail))
        (none $tail)))))

(= (space-program:bag-labels LNil) LNil)
(= (space-program:bag-labels (LCons (SpaceBag $k $bs $es $label $u) $rest))
   (LCons $label (space-program:bag-labels $rest)))

(= (space-program:select-bag $terms)
   (let* (($hbags (space-program:collect-homogeneous-bags $terms $terms))
          ($fbags (space-program:collect-flat-bags $terms $terms))
          ($all (gslt:append $hbags $fbags)))
     (case $all
       ((LNil
         (Err (SpaceShapeMismatch noBag none
                "no space bag collection constructor found (expected a flattening HashBag of its own sort with a nullary unit, or a non-recursive flat HashBag)")))
        ((LCons $single LNil) (Ok $single))
        ((LCons $first (LCons $second $more))
         (Err (SpaceShapeMismatch severalBags (space-program:bag-labels $all)
                "several space bag constructors are declared")))))))

; ---- walking taken members (Recognizer.walkMember / walkArgs) ----

(= (space-program:expect-of $param)
   (case $param
     (((psimple $n (tbase $s)) (ExpSort $s))
      ((psimple $n $t) (ExpOther $t))
      ((pabs $o $n (tarrow (tbase $d) (tbase $s))) (ExpBody (tarrow (tbase $d) (tbase $s)) $s))
      ((pabs $o $n $t) (ExpOther $t))
      ((pmulti $ns $n $t) (ExpOther $t)))))

(= (space-program:walk-member $terms $bag $rule $inside $bound $expect $pat)
   (case $pat
     (((fvar $x)
       (case $expect
         (((ExpSort $s) (Ok (LCons (OccUnknown $x (tbase $s) $bound) LNil)))
          ((ExpBody $ty $s) (Ok (LCons (OccUnknown $x $ty $bound) LNil)))
          ((ExpOther $ty) (Ok (LCons (OccUnknown $x $ty $bound) LNil))))))
      ((bvar $idx)
       (if $bound
           (Ok (LCons (OccIndex $expect) LNil))
           (Err (SpaceShapeMismatch notReaction $rule
                  "bound variable stands outside any binder in a reaction member"))))
      ((apply $c $args)
       (case $expect
         (((ExpSort $s)
           (case (gslt:find-rule $c $terms)
             (((some (grule $l $cat $params $alg $rep))
               (if (== (Key $cat) (Key $s))
                   (if (== (Key $c) (Key $bag))
                       (Err (SpaceShapeMismatch matchedInside ($rule $c)
                              "a reaction member matches inside the space bag constructor"))
                       (case (space-program:walk-args $terms $bag $rule $c $bound $params $args)
                         (((Ok $inner) (Ok (LCons (OccFormer $c $s) $inner)))
                          ((Err $e) (Err $e)))))
                   (Err (SpaceShapeMismatch notReaction $rule
                          "a constructor in a reaction member does not match its expected sort"))))
              (none (Err (SpaceShapeMismatch notReaction $rule
                           "a reaction member mentions an undeclared constructor"))))))
          ($badExp (Err (SpaceShapeMismatch notReaction $rule
                          "a constructor application stands where a binder or collection is expected"))))))
      ((lambda $hint $body)
       (case $expect
         (((ExpBody $ty $s) (space-program:walk-member $terms $bag $rule $inside True (ExpSort $s) $body))
          ($badExp (Err (SpaceShapeMismatch notReaction $rule
                          "a lambda abstraction stands where no abstraction is expected"))))))
      ((coll $kind $elems $rest)
       (Err (SpaceShapeMismatch matchedInside ($rule $inside)
              "a reaction member matches inside a collection other than the space bag")))
      ($other
       (Err (SpaceShapeMismatch notReaction $rule
              "a reaction member uses a pattern form outside the space-program class"))))))

(= (space-program:walk-args $terms $bag $rule $c $bound LNil LNil) (Ok LNil))
(= (space-program:walk-args $terms $bag $rule $c $bound (LCons $p $ps) (LCons $a $as))
   (case (space-program:walk-member $terms $bag $rule $c $bound (space-program:expect-of $p) $a)
     (((Err $e) (Err $e))
      ((Ok $here)
       (case (space-program:walk-args $terms $bag $rule $c $bound $ps $as)
         (((Err $e2) (Err $e2))
          ((Ok $more) (Ok (gslt:append $here $more)))))))))
(= (space-program:walk-args $terms $bag $rule $c $bound LNil (LCons $a $as))
   (Err (SpaceShapeMismatch notReaction $rule "constructor arity mismatch in a reaction member")))
(= (space-program:walk-args $terms $bag $rule $c $bound (LCons $p $ps) LNil)
   (Err (SpaceShapeMismatch notReaction $rule "constructor arity mismatch in a reaction member")))

; ---- rewrite classification and member validation ----

(= (space-program:unwrap-bag-side $bag $pat)
   (case $pat
     (((apply $c (LCons (coll bag $elems $rest) LNil))
       (if (== (Key $c) (Key $bag)) (coll bag $elems $rest) $pat))
      ($other $pat))))

(= (space-program:has-bag-rest-type $ctx $elemSort $restName)
   (case (gslt:lookup-type $ctx $restName)
     (((some (tcoll bag (tbase $s))) (== (Key $s) (Key $elemSort)))
      ($other False))))

; The checked language alone omits inference clauses. Keep the named
; declarations from the same elaboration, before projecting to five fields.
(= (space-program:read-source $path $theory)
   (case (gslt:read-theory-in $path $theory LNil)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:read-presentation $name $value)
         (((Presentation $language (gvalue $items $exports $inst $bin $notation))
           (case (gslt:document-language by-kind $language)
             (((gslt:language $lang) (SpaceReading $lang $items))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; Collect *all* signatures and clauses for a judgment. A second derivation
; can change the truth of a negative question even if its first clause fits.
(= (space-program:definition $name LNil) (SpaceDefinition LNil LNil))
(= (space-program:definition $name (LCons (item $origin $label $body) $items))
   (let (SpaceDefinition $decls $rules) (space-program:definition $name $items)
     (case $body
       (((djudgment $j $ports $inputs $obs)
         (SpaceDefinition
           (if (== (Key $j) (Key $name))
               (LCons (SpaceSignature $origin $ports $inputs $obs) $decls) $decls)
           $rules))
        ((dinference $tag $ctx $premises (judgment $j $args))
         (SpaceDefinition $decls
           (if (== (Key $j) (Key $name))
               (LCons (SpaceClause $origin $ctx $premises $args) $rules) $rules)))
        ($other (SpaceDefinition $decls $rules))))))

(= (space-program:two-variables $ctx $x $tx $y $ty)
   (and (== (gslt:length $ctx) 2)
        (and (not (== (Key $x) (Key $y)))
             (and (== (Key (gslt:lookup-type $ctx $x)) (Key (some $tx)))
                  (== (Key (gslt:lookup-type $ctx $y)) (Key (some $ty)))))))

(= (space-program:membership-ports $ports $bagSort $elemSort)
   (== (Key $ports) (Key (PortTelescope LNil (LCons (tbase $bagSort) (LCons (tbase $elemSort) LNil))))))

; A membership judgment has exactly the unconditional clause
;     J({x, ...tail}, x)
; at the two input sorts of this particular bag. Names are immaterial.
(= (space-program:membership $items $bagSort $elemSort $bag $name)
   (case (space-program:definition $name $items)
     (((SpaceDefinition
         (LCons (SpaceSignature $origin $ports 2 ordinary) LNil)
         (LCons (SpaceClause $where $ctx LNil
                   (LCons $world (LCons (fvar $x) LNil))) LNil))
       (case (space-program:unwrap-bag-side $bag $world)
         (((coll bag (LCons (fvar $y) LNil) (some $tail))
           (and (space-program:membership-ports $ports $bagSort $elemSort)
                (and (== (Key $x) (Key $y))
                     (space-program:two-variables $ctx $x (tbase $elemSort) $tail (tcoll bag (tbase $elemSort))))))
          ($other False))))
      ($other False))))

; The elaborator introduces a judgment for "not J". Check its origin,
; argument forwarding and unique clause rather than relying on its spelling.
(= (space-program:negative-membership $items $bagSort $elemSort $bag $name)
   (case (space-program:definition $name $items)
     (((SpaceDefinition
         (LCons (SpaceSignature (origin (absent $d) judgment $dj) $ports 2 ordinary) LNil)
         (LCons (SpaceClause (origin (absent $i) inference $ij) $ctx
                   (LCons (absent (judgment $positive $args)) LNil)
                   (LCons (fvar $a) (LCons (fvar $b) LNil))) LNil))
       (and (== (Key ($d $dj)) (Key ($i $ij)))
            (and (space-program:membership-ports $ports $bagSort $elemSort)
                 (and (space-program:two-variables $ctx $a (tbase $bagSort) $b (tbase $elemSort))
                      (and (== (Key $args) (Key (LCons (fvar $a) (LCons (fvar $b) LNil))))
                           (space-program:membership $items $bagSort $elemSort $bag $positive))))))
      ($other False))))

; Bag order does not matter. Count each member before removing all of its
; occurrences, so replacing a second copy by another member is detected.
(= (space-program:same-members LNil $ys) (space-program:is-nil $ys))
(= (space-program:same-members (LCons $x $xs) $ys)
   (if (== (+ 1 (space-program:count-name $x $xs)) (space-program:count-name $x $ys))
       (space-program:same-members (gslt:remove-name $x $xs) (gslt:remove-name $x $ys))
       False))

; A copy of the input may rename its binders. Before comparing the two
; bags modulo alpha, resolve the arguments of every parameter in its
; own lexical scope. Erasing just the hints would also erase permutations.
(= (space-program:resolved-node (ByName $places $labels) $node)
   (case $node
     (((lambda $hint $body) (lambda none $body))
      ((fvar $x)
       (case (place:arguments-by (place:reading LNil $places LNil) $x $labels)
         (((some $args) (SpaceUse $x $args))
          (none (gslt:bad "missing binder in a copy of the input" $x)))))
      ($other $other))))

(= (space-program:resolved-rows $places LNil) LNil)
(= (space-program:resolved-rows $places (LCons $row $rows))
   (LCons (ast:fold-extended space-program:resolved-node scope:bind place:same (ByName $places LNil) $row)
          (space-program:resolved-rows $places $rows)))

(= (space-program:input-agrees $rows $take $make $premises)
   (if (== (Key $rows) (Key $take)) True
       (let* (($places (space-program:take-places $take $make (place:parts $premises $premises)))
              ($actual (space-program:resolved-rows $places $rows))
              ($needed (space-program:resolved-rows $places $take)))
         (and (== (gslt:bad-in ($actual $needed)) none) (space-program:same-members $actual $needed)))))

(= (space-program:complete-input $bag $world (SpaceInput $take $make $rest $premises))
   (case (space-program:unwrap-bag-side $bag $world)
     (((coll bag $rows $tail)
       (and (== (Key $rest) (Key $tail))
            (space-program:input-agrees $rows $take $make $premises)))
      ($other False))))

; A complete source bag includes the members that will be taken. Checking
; only its tail, or only a redex that can be put in a larger parallel
; context, would permit a step beside a blocker.
(= (space-program:absence-tests $items $spaceBag $name $input LNil) (Ok LNil))
(= (space-program:absence-tests $items $spaceBag $name $input (LCons $premise $more))
   (case (Pair $spaceBag $premise)
     (((Pair (SpaceBag flat $bs $es $bag $unit)
             (query $negative (LCons $world (LCons $pattern LNil))))
       (if (not (space-program:complete-input $bag $world $input))
           (Err (SpaceShapeMismatch partialGuard $name "a membership guard must inspect the complete input bag"))
           (if (space-program:negative-membership $items $bs $es $bag $negative)
               (case (space-program:absence-tests $items $spaceBag $name $input $more)
                 (((Ok $tests) (Ok (LCons $pattern $tests)))
                  ((Err $e) (Err $e))))
               (Err (SpaceShapeMismatch notMembership ($name $negative)
                      "a guard needs the negation of a single unconditional bag membership clause")))))
      ($other (Err (SpaceShapeMismatch notReaction $name
                     "only a whole input bag of a distinct sort can test membership"))))))

(= (space-program:classify-rewrite $terms $spaceBag (rewrite $name $ctx $premises $left $right $bindings))
   (let (SpaceBag $kind $bagSort $elemSort $bag $unit) $spaceBag
     (let* (($l (space-program:unwrap-bag-side $bag $left))
            ($r (space-program:unwrap-bag-side $bag $right)))
       (case $premises
         (((LCons (step (fvar $a) (fvar $b)) LNil)
           (case (Pair $l $r)
             (((Pair (coll bag (LCons (fvar $a2) LNil) (some $x))
                     (coll bag (LCons (fvar $b2) LNil) (some $y)))
               (if (and (== (Key $a) (Key $a2))
                   (and (== (Key $b) (Key $b2))
                   (and (== (Key $x) (Key $y))
                   (and (not (== (Key $a) (Key $b)))
                   (and (not (== (Key $a) (Key $x)))
                   (and (not (== (Key $b) (Key $x)))
                        (space-program:has-bag-rest-type $ctx $elemSort $x)))))))
                   RWCongruence
                   RWOther))
              ($otherPair RWOther))))
          ((LCons (query $q $args) $others)
           (if (space-program:no-eq-extra $bindings)
               (case (space-program:classify-rewrite $terms $spaceBag
                       (rewrite $name $ctx LNil $left $right $bindings))
                 (((RWReaction $take $make (some $x)) (RWReaction $take $make (some $x)))
                  ($other RWOther)))
               RWOther))
          (LNil
           (case (Pair $l $r)
             (((Pair (coll bag $take (some $x)) (coll bag $make (some $y)))
               (if (and (== (Key $x) (Key $y))
                   (and (not (space-program:is-nil $take))
                        (space-program:has-bag-rest-type $ctx $elemSort $x)))
                   (RWReaction $take $make (some $x))
                   RWOther))
              ($otherPair
               (case $left
                 (((apply $c $args)
                   (if (== (Key (space-program:ctor-category $terms $c)) (Key (some $elemSort)))
                       (RWReaction (LCons $left LNil) (LCons $right LNil) none)
                       RWOther))
                  ($otherLeft RWOther)))))))
          ($otherPrem RWOther))))))

(= (space-program:any-congruence $terms $spaceBag LNil) False)
(= (space-program:any-congruence $terms $spaceBag (LCons $rw $rws))
   (if (== (Key (space-program:classify-rewrite $terms $spaceBag $rw)) (Key RWCongruence))
       True
       (space-program:any-congruence $terms $spaceBag $rws)))

(= (space-program:taken-head $bag $unit $rule $pat)
   (case $pat
     (((apply $c $args)
       (if (or (== (Key $c) (Key $bag)) (== (Key (some $c)) (Key $unit)))
           (Err (SpaceShapeMismatch takesNonMember ($rule $c)
                  "a reaction takes a member headed by the space bag or its unit"))
           (Ok unit)))
      ((fvar $x)
       (Err (SpaceShapeMismatch takesUnknown ($rule $x)
              "a reaction takes a bare unknown member")))
      ($other (Ok unit)))))

(= (space-program:check-taken-heads $bag $unit $rule LNil) (Ok unit))
(= (space-program:check-taken-heads $bag $unit $rule (LCons $t $ts))
   (case (space-program:taken-head $bag $unit $rule $t)
     (((Err $e) (Err $e))
      ((Ok $u) (space-program:check-taken-heads $bag $unit $rule $ts)))))

(= (space-program:walk-members $terms $elemSort $bag $rule LNil) (Ok LNil))
(= (space-program:walk-members $terms $elemSort $bag $rule (LCons $t $ts))
   (case (space-program:walk-member $terms $bag $rule $bag False (ExpSort $elemSort) $t)
     (((Err $e) (Err $e))
      ((Ok $here)
       (case (space-program:walk-members $terms $elemSort $bag $rule $ts)
         (((Err $e2) (Err $e2))
          ((Ok $more) (Ok (gslt:append $here $more)))))))))

(= (space-program:member-occurrences $terms $elemSort $bag $unit $rule $take)
   (case (space-program:check-taken-heads $bag $unit $rule $take)
     (((Err $e) (Err $e))
      ((Ok $u) (space-program:walk-members $terms $elemSort $bag $rule $take)))))

(= (space-program:unknowns-of LNil) LNil)
(= (space-program:unknowns-of (LCons (OccUnknown $x $ty $b) $rest))
   (LCons $x (space-program:unknowns-of $rest)))
(= (space-program:unknowns-of (LCons (OccFormer $c $s) $rest))
   (space-program:unknowns-of $rest))
(= (space-program:unknowns-of (LCons (OccIndex $expect) $rest))
   (space-program:unknowns-of $rest))

(= (space-program:find-unbound $bound $rest LNil) none)
(= (space-program:find-unbound $bound $rest (LCons $x $xs))
   (if (and (not (gslt:member $x $bound)) (not (== (Key (some $x)) (Key $rest))))
       (some $x)
       (space-program:find-unbound $bound $rest $xs)))

(= (space-program:rest-read $take $make $rest)
   (case $rest
     ((none none)
      ((some $rname)
       (if (or (gslt:member $rname (gslt:names-list $take))
               (gslt:member $rname (gslt:names-list $make)))
           (some $rname)
           none)))))

; The source of a reaction is a member, a bag with a retained tail, or a
; whole input with that tail and observations of the pre-state. A test can
; refer to the bindings of a take. It cannot bind an unknown for a make.
(= (space-program:reaction-source $items $terms $spaceBag $name $take $make $rest $bound $premises)
   (case (space-program:absence-tests $items $spaceBag $name (SpaceInput $take $make $rest $premises) $premises)
     (((Err $e) (Err $e))
      ((Ok LNil) (Ok $rest))
      ((Ok $tests)
       (let (SpaceBag $kind $bs $es $bag $unit) $spaceBag
         (case (space-program:member-occurrences $terms $es $bag $unit $name $tests)
           (((Err $e2) (Err $e2))
            ((Ok $observed)
             (case (space-program:find-unbound $bound none (space-program:unknowns-of $observed))
               (((some $x) (Err (SpaceShapeMismatch unboundGuard ($name $x)
                               "a membership test uses a name not supplied by a taken member")))
                (none (Ok (WholeInput $rest $tests $observed)))))))))))))

(= (space-program:read-reaction $items $terms $spaceBag $congruent (rewrite $name $ctx $premises $left $right $bindings))
   (let (SpaceBag $kind $bagSort $elemSort $bag $unit) $spaceBag
     (case (space-program:classify-rewrite $terms $spaceBag (rewrite $name $ctx $premises $left $right $bindings))
       ((RWCongruence (Ok (ReadCong $name)))
        (RWOther
         (Err (SpaceShapeMismatch notReaction $name
                "expected a space reaction, a whole-bag membership test or the space bag congruence")))
        ((RWReaction $take $make $rest)
         (if (and (== (Key $rest) (Key none)) (not $congruent))
             (Err (SpaceShapeMismatch rootWithoutCongruence $name
                    "single-member rewrite requires the space bag congruence rule"))
             (case (space-program:rest-read $take $make $rest)
               (((some $rname)
                 (Err (SpaceShapeMismatch readsRest ($name $rname)
                        "a reaction member references the kept bag rest variable")))
                (none
                 (case (space-program:member-occurrences $terms $elemSort $bag $unit $name $take)
                   (((Err $e) (Err $e))
                    ((Ok $occs)
                     (let* (($bound (space-program:unknowns-of $occs))
                            ($madeNames (gslt:names-list $make)))
                       (case (space-program:find-unbound $bound $rest $madeNames)
                         (((some $missing)
                           (Err (SpaceShapeMismatch unboundMade ($name $missing)
                                  "a made member mentions an unknown not bound by any taken member")))
                          (none
                           (case (space-program:reaction-source $items $terms $spaceBag $name $take $make $rest $bound $premises)
                             (((Err $e3) (Err $e3))
                              ((Ok $source)
                               (Ok (ReadReact (SpaceReaction $name $take $make $source $ctx) $occs)))))))))))))))))))))

(= (space-program:read-rewrites $items $terms $spaceBag $congruent LNil) (Ok (Pair LNil LNil)))
(= (space-program:read-rewrites $items $terms $spaceBag $congruent (LCons $rw $rws))
   (case (space-program:read-reaction $items $terms $spaceBag $congruent $rw)
     (((Err $e) (Err $e))
      ((Ok $entry)
       (case (space-program:read-rewrites $items $terms $spaceBag $congruent $rws)
         (((Err $e2) (Err $e2))
          ((Ok (Pair $reacts $congs))
           (case $entry
             (((ReadCong $cname) (Ok (Pair $reacts (LCons $cname $congs))))
              ((ReadReact $r $occs) (Ok (Pair (LCons (Pair $r $occs) $reacts) $congs))))))))))))

; ---- equations, principal matching, shared unknowns, and twins ----

(= (space-program:equation-sort $terms (equation $name $ctx $premises $left $right $bindings))
   (case $left
     (((apply $c $args) (space-program:ctor-category $terms $c))
      ((fvar $x)
       (case (gslt:lookup-type $ctx $x)
         (((some (tbase $s)) (some $s))
          ($other none))))
      ($other none))))

(= (space-program:bare-coll-kind-at $sort $kind LNil) False)
(= (space-program:bare-coll-kind-at $sort $kind (LCons (grule $l $cat $ps $alg $rep) $rest))
   (if (and (== (Key $cat) (Key $sort)) (== (Key $rep) (Key bare)))
       (case $ps
         (((LCons (psimple $pn (tcoll $k $elem)) LNil)
           (if (== (Key $k) (Key $kind)) True (space-program:bare-coll-kind-at $sort $kind $rest)))
          ($other (space-program:bare-coll-kind-at $sort $kind $rest))))
       (space-program:bare-coll-kind-at $sort $kind $rest)))

(= (space-program:atomic-side $terms $sort $unit $ctx $pat)
   (case $pat
     (((apply $label $args) (not (== (Key (some $label)) (Key $unit))))
      ((fvar $name)
       (case (gslt:lookup-type $ctx $name)
         (((some (tbase $s)) (not (== (Key $s) (Key $sort))))
          ($other True))))
      ((coll $kind $elems $rest)
       (not (space-program:bare-coll-kind-at $sort $kind $terms)))
      ((subst $b $v) False)
      ($other True))))

(= (space-program:between-atoms $terms $sort $unit (equation $name $ctx $premises $left $right $bindings))
   (and (space-program:atomic-side $terms $sort $unit $ctx $left)
        (space-program:atomic-side $terms $sort $unit $ctx $right)))

(= (space-program:read-equations $terms $bagSort $unit LNil) (Ok LNil))
(= (space-program:read-equations $terms $bagSort $unit (LCons (equation $name $ctx $premises $left $right $bindings) $rest))
   (if (not (space-program:is-nil $premises))
       (Err (SpaceShapeMismatch conditionalEquation $name
              "a conditional equation needs the scoped step relation"))
       (if (not (space-program:between-atoms $terms $bagSort $unit (equation $name $ctx $premises $left $right $bindings)))
           (Err (SpaceShapeMismatch composes $name
                  "equation composes, uses the space bag unit, or substitutes on one side"))
           (case (space-program:equation-sort $terms (equation $name $ctx $premises $left $right $bindings))
             ((none (Err (SpaceShapeMismatch unsorted $name
                           "the sort of an equation cannot be read from its left side")))
              ((some $sort)
               (case (space-program:read-equations $terms $bagSort $unit $rest)
                 (((Err $e) (Err $e))
                  ((Ok $more) (Ok (LCons (SpaceEq $name $sort) $more)))))))))))

(= (space-program:eq-sorts LNil) LNil)
(= (space-program:eq-sorts (LCons (SpaceEq $n $s) $rest)) (LCons $s (space-program:eq-sorts $rest)))

(= (space-program:retraction-side $terms $bagSort $elemSort $name $ctx $expanded $var)
   (case (Pair $expanded $var)
     (((Pair (apply $q (LCons (apply $d (LCons (fvar $x) LNil)) LNil)) (fvar $x2))
       (if (and (== (Key $x) (Key $x2)) (not (== (Key $q) (Key $d))))
           (case $ctx
             (((LCons ($x3 (tbase $nameSort)) LNil)
               (if (== (Key $x) (Key $x3))
                   (case (Pair (gslt:find-rule $q $terms) (gslt:find-rule $d $terms))
                     (((Pair (some (grule $ql $qcat (LCons (psimple $qp (tbase $procSort)) LNil) $qa $qr))
                             (some (grule $dl $dcat (LCons (psimple $dp (tbase $darg)) LNil) $da $dr)))
                       (if (and (== (Key $qcat) (Key $nameSort))
                           (and (== (Key $dcat) (Key $procSort))
                           (and (== (Key $darg) (Key $nameSort))
                           (and (or (== $elemSort structural) (== (Key $procSort) (Key $elemSort)))
                           (and (not (== (Key $nameSort) (Key $procSort)))
                                (not (== (Key $nameSort) (Key $bagSort))))))))
                           (some (SpaceTwin $name $nameSort $procSort $q $d))
                           none))
                      ($miss none)))
                   none))
              ($miss2 none)))
           none))
      ($other none))))

(= (space-program:no-eq-extra $extra)
   (case $extra
     ((none True)
      (LNil True)
      ((parameters LNil) True)
      ($other False))))

(= (space-program:retraction-of $terms $bagSort $elemSort (equation $name $ctx $premises $left $right $bindings))
   (if (and (space-program:is-nil $premises) (space-program:no-eq-extra $bindings))
       (case (space-program:retraction-side $terms $bagSort $elemSort $name $ctx $left $right)
         (((some $tw) (some $tw))
          (none (space-program:retraction-side $terms $bagSort $elemSort $name $ctx $right $left))))
       none))

(= (space-program:collect-twins $terms $bagSort $elemSort LNil) LNil)
(= (space-program:collect-twins $terms $bagSort $elemSort (LCons $eq $eqs))
   (let $tail (space-program:collect-twins $terms $bagSort $elemSort $eqs)
     (case (space-program:retraction-of $terms $bagSort $elemSort $eq)
       (((some $tw) (LCons $tw $tail))
        (none $tail)))))

(= (space-program:has-former-of-sort $sort LNil) False)
(= (space-program:has-former-of-sort $sort (LCons (OccFormer $c $s) $rest))
   (if (== (Key $s) (Key $sort)) True (space-program:has-former-of-sort $sort $rest)))
(= (space-program:has-former-of-sort $sort (LCons (OccUnknown $x $ty $b) $rest))
   (space-program:has-former-of-sort $sort $rest))
(= (space-program:has-former-of-sort $sort (LCons (OccIndex $expect) $rest))
   (space-program:has-former-of-sort $sort $rest))

(= (space-program:has-former-named $label LNil) False)
(= (space-program:has-former-named $label (LCons (OccFormer $c $s) $rest))
   (if (== (Key $c) (Key $label)) True (space-program:has-former-named $label $rest)))
(= (space-program:has-former-named $label (LCons (OccUnknown $x $ty $b) $rest))
   (space-program:has-former-named $label $rest))
(= (space-program:has-former-named $label (LCons (OccIndex $expect) $rest))
   (space-program:has-former-named $label $rest))

(= (space-program:has-bare-take LNil) False)
(= (space-program:has-bare-take (LCons $head $rest))
   (case $head
     (((fvar $x) True)
      ($other (space-program:has-bare-take $rest)))))

(= (space-program:check-principal-eq $elemSort $eqName $eqSort LNil) (Ok unit))
(= (space-program:check-principal-eq $elemSort $eqName $eqSort (LCons (Pair (SpaceReaction $rName $tk $mk $rs $cx) $occs) $rest))
   (if (or (space-program:has-former-of-sort $eqSort $occs)
           (and (== (Key $eqSort) (Key $elemSort)) (space-program:has-bare-take $tk)))
       (Err (SpaceShapeMismatch notPrincipal ($eqName $rName)
              "an equation acts on the sort of a constructor matched by a reaction (non-principal matching)"))
       (space-program:check-principal-eq $elemSort $eqName $eqSort $rest)))

(= (space-program:check-principal $elemSort LNil $reacts) (Ok unit))
(= (space-program:check-principal $elemSort (LCons (SpaceEq $eqName $eqSort) $eqs) $reacts)
   (case (space-program:check-principal-eq $elemSort $eqName $eqSort $reacts)
     (((Err $e) (Err $e))
      ((Ok $u) (space-program:check-principal $elemSort $eqs $reacts)))))

(= (space-program:check-no-twin-drop-one $eqName $drop LNil) (Ok unit))
(= (space-program:check-no-twin-drop-one $eqName $drop (LCons (Pair (SpaceReaction $rName $tk $mk $rs $cx) $occs) $rest))
   (if (space-program:has-former-named $drop $occs)
       (Err (SpaceShapeMismatch notPrincipal ($eqName $rName)
              "a reaction matches the drop constructor of a twin retraction equation (non-principal matching)"))
       (space-program:check-no-twin-drop-one $eqName $drop $rest)))

(= (space-program:check-no-twin-drop LNil $reacts) (Ok unit))
(= (space-program:check-no-twin-drop (LCons (SpaceTwin $eqName $ns $ps $q $drop) $twins) $reacts)
   (case (space-program:check-no-twin-drop-one $eqName $drop $reacts)
     (((Err $e) (Err $e))
      ((Ok $u) (space-program:check-no-twin-drop $twins $reacts)))))

(= (space-program:decided-occ $terms $bagSort $eqSorts $x LNil) True)
(= (space-program:decided-occ $terms $bagSort $eqSorts $x (LCons (OccFormer $c $s) $rest))
   (space-program:decided-occ $terms $bagSort $eqSorts $x $rest))
(= (space-program:decided-occ $terms $bagSort $eqSorts $x (LCons (OccIndex $expect) $rest))
   (space-program:decided-occ $terms $bagSort $eqSorts $x $rest))
(= (space-program:decided-occ $terms $bagSort $eqSorts $x (LCons (OccUnknown $y $ty $bound) $rest))
   (if (not (== (Key $y) (Key $x)))
       (space-program:decided-occ $terms $bagSort $eqSorts $x $rest)
       (if $bound
           False
           (case $ty
             (((tbase $s)
               (if (or (gslt:member $s $eqSorts)
                       (not (gslt:member $bagSort (space-program:reaches $terms $s))))
                   (space-program:decided-occ $terms $bagSort $eqSorts $x $rest)
                   False))
              ($other False))))))

(= (space-program:check-shared-vars $terms $bagSort $eqSorts $rName $occs $allUnknowns LNil) (Ok unit))
(= (space-program:check-shared-vars $terms $bagSort $eqSorts $rName $occs $allUnknowns (LCons $x $xs))
   (if (and (>= (space-program:count-name $x $allUnknowns) 2)
            (not (space-program:decided-occ $terms $bagSort $eqSorts $x $occs)))
       (Err (SpaceShapeMismatch sharedUndecided ($rName $x)
              "a shared unknown stands under a binder or at a sort whose equality is not decided by the space-program theory"))
       (space-program:check-shared-vars $terms $bagSort $eqSorts $rName $occs $allUnknowns $xs)))

; Membership compares written rows. Absence survives a change of
; representative only if no equation can act anywhere in a tested row.
; Inspect each fixed node, including a bound name. At an unknown, any
; constructor reachable from its sort can occur in an instantiation.
(= (space-program:disjoint-sorts $eqs LNil) True)
(= (space-program:disjoint-sorts $eqs (LCons $s $ss))
   (if (gslt:member $s $eqs) False (space-program:disjoint-sorts $eqs $ss)))

(= (space-program:stable-sorts $terms $eqs LNil) True)
(= (space-program:stable-sorts $terms $eqs (LCons $s $ss))
   (if (space-program:disjoint-sorts $eqs (space-program:reaches $terms $s))
       (space-program:stable-sorts $terms $eqs $ss) False))

(= (space-program:stable-site $terms $eqs (OccFormer $c $s)) (not (gslt:member $s $eqs)))
(= (space-program:stable-site $terms $eqs (OccIndex $expect))
   (case $expect (((ExpSort $s) (not (gslt:member $s $eqs))) ($other False))))
(= (space-program:stable-site $terms $eqs (OccUnknown $x $ty $bound))
   (let $sorts (space-program:type-base-names $ty)
     (if (space-program:is-nil $sorts) False (space-program:stable-sorts $terms $eqs $sorts))))

(= (space-program:stable-tests $terms $eqs LNil) True)
(= (space-program:stable-tests $terms $eqs (LCons $site $rest))
   (if (space-program:stable-site $terms $eqs $site)
       (space-program:stable-tests $terms $eqs $rest) False))

(= (space-program:stable-guard $terms $eqs $source)
   (if (space-program:is-nil $eqs) True
       (case $source
         (((WholeInput $tail $tests $seen) (space-program:stable-tests $terms $eqs $seen))
          ($plain True)))))

(= (space-program:check-shared $terms $bagSort $eqSorts LNil) (Ok unit))
(= (space-program:check-shared $terms $bagSort $eqSorts (LCons (Pair (SpaceReaction $rName $tk $mk $rs $cx) $occs) $rest))
   (if (space-program:stable-guard $terms $eqSorts $rs)
       (let $unknowns (space-program:unknowns-of $occs)
         (case (space-program:check-shared-vars $terms $bagSort $eqSorts $rName $occs $unknowns $unknowns)
           (((Err $e) (Err $e))
            ((Ok $u) (space-program:check-shared $terms $bagSort $eqSorts $rest)))))
       (Err (SpaceShapeMismatch unstableGuard $rName
              "an equation may change a representative used by a membership test"))))

(= (space-program:strip-occs LNil) LNil)
(= (space-program:strip-occs (LCons (Pair $r $occs) $rest))
   (LCons $r (space-program:strip-occs $rest)))

; ---- recognizer entry point ----

; Do not let a guard run between two administrative steps that expose the
; members of a bag. For a guarded flat space the single root carrier opens
; when it enters the space. Its members cannot contain another such bag.
(= (space-program:carrier-kind $kind LNil) $kind)
(= (space-program:carrier-kind $kind (LCons (Pair (SpaceReaction $n $t $m $source $ctx) $occs) $rest))
   (case $source
     (((WholeInput $tail $tests $seen) flat-open)
      ($plain (space-program:carrier-kind $kind $rest)))))

(= (space-program:opens-input $kind)
   (or (== (Key $kind) (Key homogeneous)) (== (Key $kind) (Key flat-open))))

(= (space-program:recognize $lang) (space-program:recognize-with $lang LNil))
(= (space-program:recognize-with $lang $items)
   (let (language $lname $types $terms $equations $rewrites) $lang
     (if (space-program:is-nil $rewrites)
         (Err (SpaceShapeMismatch noReactions none
                "presentation declares no rewrites (e.g. judgments-only or empty page)"))
         (case (space-program:select-bag $terms)
           (((Err $e) (Err $e))
            ((Ok $spaceBag)
             (let* (((SpaceBag $kind $bagSort $elemSort $bag $unit) $spaceBag)
                    ($congruent (space-program:any-congruence $terms $spaceBag $rewrites)))
               (case (space-program:other-collection $bagSort $bag $terms)
                 (((some $otherC)
                   (Err (SpaceShapeMismatch otherCollection $otherC
                          "another constructor of the space bag sort is a collection or declares collection laws")))
                  (none
                   (case (space-program:read-rewrites $items $terms $spaceBag $congruent $rewrites)
                     (((Err $e2) (Err $e2))
                      ((Ok (Pair $reacts $congs))
                       (if (space-program:is-nil $reacts)
                           (Err (SpaceShapeMismatch noReactions none
                                  "presentation declares no space reactions"))
                           (case (space-program:read-equations $terms $bagSort $unit $equations)
                             (((Err $e3) (Err $e3))
                              ((Ok $eqs)
                               (let $eqSorts (space-program:eq-sorts $eqs)
                                 (case (space-program:check-principal $elemSort $eqs $reacts)
                                   (((Err $e4) (Err $e4))
                                    ((Ok $u1)
                                     (case (space-program:check-shared $terms $bagSort $eqSorts $reacts)
                                       (((Err $e5) (Err $e5))
                                        ((Ok $u2)
                                         (let $twins (space-program:collect-twins $terms $bagSort $elemSort $equations)
                                           (case (space-program:check-no-twin-drop $twins $reacts)
                                             (((Err $e6) (Err $e6))
                                              ((Ok $u3)
                                               (Ok (SpaceShape (space-program:carrier-kind $kind $reacts) $bagSort $elemSort $bag $unit
                                                     (space-program:strip-occs $reacts) $congs $eqs $twins))))))))))))))))))))))))))))))

(= (space-program:verdict $lang)
   (case (space-program:recognize $lang)
     (((Ok $shape) (SpaceAccepted $shape))
      ((Err $ref) $ref))))

(= (space-program:recognize-module $path $theory)
   (case (space-program:read-source $path $theory)
     (((SpaceReading $lang $items)
       (case (space-program:recognize-with $lang $items)
         (((Ok $shape) (SpaceAccepted $shape))
          ((Err $ref) $ref))))
      ((gslt:invalid $why $what) (SpaceShapeMismatch readError $what $why)))))

; ---- sort inhabitance check ----

; A function field can return a closed term or one of its own
; arguments. The additional sorts are local to this field, even when
; two fields of the constructor have the same codomain.
(= (space-program:productive-body $known $ty)
   (case $ty
     (((tbase $result) (gslt:member $result $known))
      ((tarrow (tbase $domain) $body) (space-program:productive-body (LCons $domain $known) $body))
      ($other False))))

(= (space-program:param-productive $known $param)
   (case $param
     (((psimple $n (tcoll $k $e)) True)
      ((psimple $n $ty) (space-program:productive-body $known $ty))
      ((pabs $o $n (tarrow $d $c)) (space-program:productive-body $known (tarrow $d $c)))
      ($other False))))

(= (space-program:all-params-productive $known LNil) True)
(= (space-program:all-params-productive $known (LCons $p $ps))
   (if (space-program:param-productive $known $p)
       (space-program:all-params-productive $known $ps)
       False))

(= (space-program:productive-step-terms $known LNil) LNil)
(= (space-program:productive-step-terms $known (LCons (grule $l $cat $ps $alg $rep) $rest))
   (let $tail (space-program:productive-step-terms $known $rest)
     (if (space-program:all-params-productive $known $ps)
         (LCons $cat $tail)
         $tail)))

(= (space-program:found-iter $terms $n $known)
   (if (<= $n 0)
       $known
       (let* (($added (space-program:productive-step-terms $known $terms))
              ($next (gslt:dedup (gslt:append $known $added))))
         (space-program:found-iter $terms (- $n 1) $next))))

(= (space-program:inhabited-sorts $terms)
   (let $steps (+ (gslt:length $terms) 1)
     (space-program:found-iter $terms $steps LNil)))

(= (space-program:check-reaction-sorts $inhabited LNil) (Ok unit))
(= (space-program:check-reaction-sorts $inhabited (LCons (SpaceReaction $rName $tk $mk $rs $ctx) $rest))
   (case (space-program:check-ctx-sorts $inhabited $rName $ctx)
     (((Err $e) (Err $e))
      ((Ok $u) (space-program:check-reaction-sorts $inhabited $rest)))))

(= (space-program:check-ctx-sorts $inhabited $rName LNil) (Ok unit))
(= (space-program:check-ctx-sorts $inhabited $rName (LCons ($vn $ty) $rest))
   (case $ty
     (((tbase $s)
       (if (gslt:member $s $inhabited)
           (space-program:check-ctx-sorts $inhabited $rName $rest)
           (Err (SpaceShapeMismatch emptySort ($rName $s)
                  "a sort required by a reaction has no closed term"))))
      ($other (space-program:check-ctx-sorts $inhabited $rName $rest)))))

; ---- check all non-bag equations are supported twin retractions ----

(= (space-program:twin-eq-names LNil) LNil)
(= (space-program:twin-eq-names (LCons (SpaceTwin $eqName $ns $ps $q $d) $rest))
   (LCons $eqName (space-program:twin-eq-names $rest)))

(= (space-program:check-direct-equations $twinNames LNil) (Ok unit))
(= (space-program:check-direct-equations $twinNames (LCons (SpaceEq $eqName $eqSort) $rest))
   (if (gslt:member $eqName $twinNames)
       (space-program:check-direct-equations $twinNames $rest)
       (Err (SpaceShapeMismatch generalEquation $eqName
              "this equation requires conversion at a focus"))))

(= (space-program:check-unique-twin-sorts $seen LNil) (Ok unit))
(= (space-program:check-unique-twin-sorts $seen (LCons (SpaceTwin $eqName $ns $ps $q $d) $rest))
   (if (gslt:member $ns $seen)
       (Err (SpaceShapeMismatch generalEquation $eqName
              "multiple twin retractions are declared for the same sort"))
       (space-program:check-unique-twin-sorts (LCons $ns $seen) $rest)))

; ---- twin-pair lookup and retraction normalization ----

(= (space-program:twin-for-name-sort $sort LNil) none)
(= (space-program:twin-for-name-sort $sort (LCons (SpaceTwin $eq $ns $ps $q $d) $rest))
   (if (== (Key $sort) (Key $ns))
       (some (SpaceTwin $eq $ns $ps $q $d))
       (space-program:twin-for-name-sort $sort $rest)))

(= (space-program:retraction-match $twins $outer $inner)
   (case $twins
     ((LNil False)
      ((LCons (SpaceTwin $eq $ns $ps $q $d) $rest)
       (if (and (== (Key $outer) (Key $q)) (== (Key $inner) (Key $d)))
           True
           (space-program:retraction-match $rest $outer $inner))))))

(= (space-program:normalize-retractions $twins $pat)
   (case $pat
     (((apply $outer (LCons $arg LNil))
       (let $normArg (space-program:normalize-retractions $twins $arg)
         (case $normArg
           (((apply $inner (LCons $x LNil))
             (if (space-program:retraction-match $twins $outer $inner)
                 $x
                 (apply $outer (LCons $normArg LNil))))
            ($other (apply $outer (LCons $normArg LNil)))))))
      ((apply $c $args) (apply $c (space-program:normalize-retractions-list $twins $args)))
      ((lambda $h $b) (lambda $h (space-program:normalize-retractions $twins $b)))
      ((mlambda $k $ns $b) (mlambda $k $ns (space-program:normalize-retractions $twins $b)))
      ((subst $b $v) (subst (space-program:normalize-retractions $twins $b) (space-program:normalize-retractions $twins $v)))
      ((coll $k $es $r) (coll $k (space-program:normalize-retractions-list $twins $es) $r))
      ($leaf $leaf))))

(= (space-program:normalize-retractions-list $twins LNil) LNil)
(= (space-program:normalize-retractions-list $twins (LCons $p $ps))
   (LCons (space-program:normalize-retractions $twins $p) (space-program:normalize-retractions-list $twins $ps)))

; ---- binder scopes for reaction lowering and term encoding ----
; Each entry pairs the source hint with the generated slot. Both the
; lexical scope and dependencies are ordered innermost first.
;   (TwinSlot X0 X1 NAME-SORT PROC-SORT QUOTE DROP)
;   (SingleSlot X0 DOM-SORT)
;   (AwaitTwinSlot Q QUOTE DROP)
;   (AwaitDirectSlot Q DOM-SORT)

(= (space-program:scope-var-count LNil) 0)
(= (space-program:scope-var-count (LCons (SpaceBinder $hint $slot) $rest))
   (+ (case $slot (((TwinSlot $x0 $x1 $ns $ps $q $d) 2) ($other 1)))
      (space-program:scope-var-count $rest)))

(= (space-program:scope-labels LNil) LNil)
(= (space-program:scope-labels (LCons (SpaceBinder $hint $slot) $rest))
   (LCons $hint (space-program:scope-labels $rest)))

; Project the lexical scope before expanding a two-variable slot. A
; permutation moves the entire slot and keeps its two components together.
(= (space-program:select-slots $scope LNil) LNil)
(= (space-program:select-slots $scope (LCons (bvar $idx) $rest))
   (let (some (SpaceBinder $hint $slot)) (gslt:nth $scope $idx)
     (LCons $slot (space-program:select-slots $scope $rest))))

(= (space-program:slots-at $name $deps $scope)
   (case (gslt:arguments-at LNil $name $deps (space-program:scope-labels $scope))
     (((some $args) (some (space-program:select-slots $scope $args)))
      (none none))))

(= (space-program:scope-names-outer LNil) LNil)
(= (space-program:scope-names-outer (LCons (TwinSlot $x0 $x1 $ns $ps $q $d) $rest))
   (gslt:append (space-program:scope-names-outer $rest) (LCons $x0 (LCons $x1 LNil))))
(= (space-program:scope-names-outer (LCons (SingleSlot $x0 $ds) $rest))
   (gslt:append (space-program:scope-names-outer $rest) (LCons $x0 LNil)))
(= (space-program:scope-names-outer (LCons (AwaitTwinSlot $q $qt $dr) $rest))
   (gslt:append (space-program:scope-names-outer $rest) (LCons $q LNil)))
(= (space-program:scope-names-outer (LCons (AwaitDirectSlot $q $ds) $rest))
   (gslt:append (space-program:scope-names-outer $rest) (LCons $q LNil)))

(= (space-program:open-slot $twins $domSort $scope)
   (let $idx (space-program:scope-var-count $scope)
     (case (space-program:twin-for-name-sort $domSort $twins)
       (((some (SpaceTwin $eq $ns $ps $q $d))
         (let* (($idx1 (+ $idx 1))
                ($x0 (format-args "x{}" ($idx)))
                ($x1 (format-args "x{}" ($idx1))))
           (TwinSlot $x0 $x1 $ns $ps $q $d)))
        (none
         (let $x0 (format-args "x{}" ($idx))
           (SingleSlot $x0 $domSort)))))))

(= (space-program:wrap-slot $slot $bodyText)
   (case $slot
     (((TwinSlot $x0 $x1 $ns $ps $q $d)
       (let* (($inner (space-program:wrap-parens (str:concat $x1 (str:concat ". " $bodyText))))
              ($outer (space-program:wrap-parens (str:concat $x0 (str:concat ". " $inner)))))
         $outer))
      ((SingleSlot $x0 $ds)
       (space-program:wrap-parens (str:concat $x0 (str:concat ". " $bodyText)))))))

(= (space-program:bvar-primary $scope $idx)
   (case (gslt:nth $scope $idx)
     (((some (SpaceBinder $hint (TwinSlot $x0 $x1 $ns $ps $q $d))) (some $x0))
      ((some (SpaceBinder $hint (SingleSlot $x0 $ds))) (some $x0))
      ((some (SpaceBinder $hint (AwaitTwinSlot $q $quote $drop))) (some (space-program:constructor $quote (LCons $q LNil))))
      ((some (SpaceBinder $hint (AwaitDirectSlot $q $ds))) (some $q))
      (none none))))

(= (space-program:bvar-twin-for-drop $scope $drop $idx)
   (case (gslt:nth $scope $idx)
     (((some (SpaceBinder $hint (TwinSlot $x0 $x1 $ns $ps $q $td)))
       (if (== (Key $drop) (Key $td)) (some $x1) none))
      ((some (SpaceBinder $hint (AwaitTwinSlot $q $qt $td)))
       (if (== (Key $drop) (Key $td)) (some $q) none))
      ($other none))))

; ---- reaction take rendering + frame extraction ----

; Use the same decisive occurrence as the judgment reader. A shallower
; use in a test or a result can restrict the dependencies of a take.
(= (space-program:take-places $take $make $parts)
   (if (space-program:is-nil (space-program:take-bound-vars-list False $take))
       LNil
       (place:all LNil (coll bag $take none) (coll bag $make none) $parts)))

(= (space-program:applied-name $x LNil) (space-program:var-token $x))
(= (space-program:applied-name $x (LCons $s $ss))
   (space-program:format-call "@apply" (LCons (space-program:var-token $x)
                                              (space-program:scope-names-outer (LCons $s $ss)))))

(= (space-program:capture $x $scope (SpaceTakes $places $known))
   (let $decisive (if (space-program:is-nil $scope) (some LNil) (place:decisive LNil $x $places))
     (case $decisive
       ((none (Err (SpaceShapeMismatch notReaction $x "no binding site for a taken unknown")))
        ((some $chosen)
         (let $deps (place:labels $chosen)
           (case (space-program:slots-at $x $deps $scope)
             ((none (Err (SpaceShapeMismatch notReaction $x "missing binder argument in a take")))
              ((some $slots)
               (if (== (gslt:dedup $slots) $slots)
                   (let $next (LCons ($x (SpaceCapture $deps $slots)) $known)
                     (Ok (Pair (space-program:applied-name $x $slots) (SpaceTakes $places $next))))
                   (Err (SpaceShapeMismatch notReaction $x "a take repeats a binder argument"))))))))))))

(= (space-program:render-take-member $terms $twins $scope $frame $pat)
   (case $pat
     (((fvar $x) (space-program:capture $x $scope $frame))
      ((bvar $i)
       (case (space-program:bvar-primary $scope $i)
         (((some $bname) (Ok (Pair $bname $frame)))
          (none (Err (SpaceShapeMismatch notReaction $i "unbound de Bruijn index in reaction take"))))))
      ((apply $c (LCons (bvar $i) LNil))
       (case (space-program:bvar-twin-for-drop $scope $c $i)
         (((some $twinVar) (Ok (Pair $twinVar $frame)))
          (none (space-program:render-take-apply $terms $twins $scope $frame $c (LCons (bvar $i) LNil))))))
      ((apply $c $args)
       (space-program:render-take-apply $terms $twins $scope $frame $c $args))
      ($other
       (Err (SpaceShapeMismatch notReaction $pat "the member pattern needs a focus"))))))

(= (space-program:render-take-apply $terms $twins $scope $frame $c $args)
   (case (gslt:find-rule $c $terms)
     (((some (grule $l $cat $params $alg $rep))
       (case (space-program:render-take-args $terms $twins $scope $frame $params $args)
         (((Err $e) (Err $e))
          ((Ok (Pair $argTexts $nextFrame))
           (Ok (Pair (space-program:constructor $c $argTexts) $nextFrame))))))
      (none (Err (SpaceShapeMismatch notReaction $c "undeclared constructor in reaction take"))))))

(= (space-program:render-take-args $terms $twins $scope $frame LNil LNil) (Ok (Pair LNil $frame)))
(= (space-program:render-take-args $terms $twins $scope $frame (LCons $param $params) (LCons $arg $args))
   (case (Pair $param $arg)
     (((Pair (pabs $po $pn (tarrow (tbase $domSort) (tbase $codSort))) (lambda $h $body))
       (let* (($slot (space-program:open-slot $twins $domSort $scope))
              ($innerScope (LCons (SpaceBinder $h $slot) $scope)))
         (case (space-program:render-take-member $terms $twins $innerScope $frame $body)
           (((Err $e) (Err $e))
            ((Ok (Pair $bodyText $frame1))
             (let $absText (space-program:wrap-slot $slot $bodyText)
               (case (space-program:render-take-args $terms $twins $scope $frame1 $params $args)
                 (((Err $e2) (Err $e2))
                  ((Ok (Pair $restTexts $frame2))
                   (Ok (Pair (LCons $absText $restTexts) $frame2)))))))))))
      ($other
       (case (space-program:render-take-member $terms $twins $scope $frame $arg)
         (((Err $e) (Err $e))
          ((Ok (Pair $argText $frame1))
           (case (space-program:render-take-args $terms $twins $scope $frame1 $params $args)
             (((Err $e2) (Err $e2))
              ((Ok (Pair $restTexts $frame2))
               (Ok (Pair (LCons $argText $restTexts) $frame2))))))))))))
(= (space-program:render-take-args $terms $twins $scope $frame LNil (LCons $a $as))
   (Err (SpaceShapeMismatch notReaction $a "arity mismatch in reaction take")))
(= (space-program:render-take-args $terms $twins $scope $frame (LCons $p $ps) LNil)
   (Err (SpaceShapeMismatch notReaction $p "arity mismatch in reaction take")))

(= (space-program:render-take-list $terms $twins $frame LNil) (Ok (Pair LNil $frame)))
(= (space-program:render-take-list $terms $twins $frame (LCons $t $ts))
   (case (space-program:render-take-member $terms $twins LNil $frame $t)
     (((Err $e) (Err $e))
      ((Ok (Pair $txt $frame1))
       (case (space-program:render-take-list $terms $twins $frame1 $ts)
         (((Err $e2) (Err $e2))
          ((Ok (Pair $txts $frame2))
           (Ok (Pair (LCons $txt $txts) $frame2)))))))))

; ---- reaction make rendering (with twin-binder reflective/ordinary substitution) ----

(= (space-program:render-bag-list LNil) "(nil)")
(= (space-program:render-bag-list (LCons $elem $rest))
   (let $tail (space-program:render-bag-list $rest)
     (space-program:format-call "cons" (LCons $elem (LCons $tail LNil)))))

(= (space-program:render-bag-call $kind $bag $elemTexts)
   (if (space-program:opens-input $kind)
       (space-program:constructor $bag $elemTexts)
       (let $consText (space-program:render-bag-list $elemTexts)
         (space-program:constructor $bag (LCons $consText LNil)))))

(= (space-program:slot-compatible $s1 $s2)
   (case (Pair $s1 $s2)
     (((Pair (TwinSlot $a0 $a1 $ns1 $ps1 $q1 $d1) (TwinSlot $b0 $b1 $ns2 $ps2 $q2 $d2))
       (and (== (Key $ns1) (Key $ns2))
       (and (== (Key $ps1) (Key $ps2))
       (and (== (Key $q1) (Key $q2))
            (== (Key $d1) (Key $d2))))))
      ((Pair (SingleSlot $a0 $ds1) (SingleSlot $b0 $ds2))
       (== (Key $ds1) (Key $ds2)))
      ($mismatch False))))

(= (space-program:scopes-compatible LNil LNil) True)
(= (space-program:scopes-compatible (LCons $s1 $r1) (LCons $s2 $r2))
   (if (space-program:slot-compatible $s1 $s2)
       (space-program:scopes-compatible $r1 $r2)
       False))
(= (space-program:scopes-compatible LNil (LCons $s2 $r2)) False)
(= (space-program:scopes-compatible (LCons $s1 $r1) LNil) False)

(= (space-program:is-collection-carrier $terms $c)
   (case (gslt:find-rule $c $terms)
     (((some (grule $l $cat (LCons (psimple $pn (tcoll $k $elem)) LNil) $alg $rep)) True)
      ($other False))))

; ---- generic two-partner reflective-await admission & lowering ----
; Recognizes any decidable 2-partner space reaction where one partner carries a
; single continuation abstraction (linearly consumed, no overlapping consumer,
; no maker of noncanonical code, no equation touching the receiver sort or ctor)
; and lowers closed receiver terms directly into `(await ...)` atoms.
; Reactions not admitted preserve the ordinary fixed-transform route.

(= (space-program:pat-mentions-ctor $ctor $pat)
   (case $pat
     (((apply $c $args)
       (if (== (Key $c) (Key $ctor))
           True
           (space-program:pat-mentions-ctor-list $ctor $args)))
      ((lambda $h $b) (space-program:pat-mentions-ctor $ctor $b))
      ((mlambda $k $ns $b) (space-program:pat-mentions-ctor $ctor $b))
      ((subst $b $v)
       (or (space-program:pat-mentions-ctor $ctor $b)
           (space-program:pat-mentions-ctor $ctor $v)))
      ((coll $k $es $r) (space-program:pat-mentions-ctor-list $ctor $es))
      ($leaf False))))

(= (space-program:pat-mentions-ctor-list $ctor LNil) False)
(= (space-program:pat-mentions-ctor-list $ctor (LCons $p $ps))
   (if (space-program:pat-mentions-ctor $ctor $p)
       True
       (space-program:pat-mentions-ctor-list $ctor $ps)))

(= (space-program:pat-mentions-fvar $name $pat)
   (case $pat
     (((fvar $x) (== (Key $x) (Key $name)))
      ((apply $c $args) (space-program:pat-mentions-fvar-list $name $args))
      ((lambda $h $b) (space-program:pat-mentions-fvar $name $b))
      ((mlambda $k $ns $b) (space-program:pat-mentions-fvar $name $b))
      ((subst $b $v)
       (or (space-program:pat-mentions-fvar $name $b)
           (space-program:pat-mentions-fvar $name $v)))
      ((coll $k $es $r)
       (or (space-program:pat-mentions-fvar-list $name $es)
           (== (Key (some $name)) (Key $r))))
      ($leaf False))))

(= (space-program:pat-mentions-fvar-list $name LNil) False)
(= (space-program:pat-mentions-fvar-list $name (LCons $p $ps))
   (if (space-program:pat-mentions-fvar $name $p)
       True
       (space-program:pat-mentions-fvar-list $name $ps)))

(= (space-program:pat-first-order-clean $pat)
   (case $pat
     (((fvar $x) True)
      ((apply $c $args) (space-program:pat-first-order-clean-list $args))
      ($other False))))

(= (space-program:pat-first-order-clean-list LNil) True)
(= (space-program:pat-first-order-clean-list (LCons $p $ps))
   (if (space-program:pat-first-order-clean $p)
       (space-program:pat-first-order-clean-list $ps)
       False))

(= (space-program:pat-fvars $pat)
   (case $pat
     (((fvar $x) (LCons $x LNil))
      ((apply $c $args) (space-program:pat-fvars-list $args))
      ((lambda $h $b) (space-program:pat-fvars $b))
      ((mlambda $k $ns $b) (space-program:pat-fvars $b))
      ((subst $b $v) (gslt:append (space-program:pat-fvars $b) (space-program:pat-fvars $v)))
      ((coll $k $es $r) (space-program:pat-fvars-list $es))
      ($leaf LNil))))

(= (space-program:pat-fvars-list LNil) LNil)
(= (space-program:pat-fvars-list (LCons $p $ps))
   (gslt:append (space-program:pat-fvars $p) (space-program:pat-fvars-list $ps)))

(= (space-program:names-have-dups LNil) False)
(= (space-program:names-have-dups (LCons $x $xs))
   (if (gslt:member $x $xs) True (space-program:names-have-dups $xs)))

(= (space-program:filter-out-names $excl LNil) LNil)
(= (space-program:filter-out-names $excl (LCons $x $xs))
   (let $tail (space-program:filter-out-names $excl $xs)
     (if (gslt:member $x $excl) $tail (LCons $x $tail))))

(= (space-program:all-ctors-binder-free $terms $pat)
   (case $pat
     (((fvar $x) True)
      ((apply $c $args)
       (case (gslt:find-rule $c $terms)
         (((some (grule $l $cat $ps $alg $rep))
           (if (space-program:params-all-simple $ps)
               (space-program:all-ctors-binder-free-list $terms $args)
               False))
          (none False))))
      ($other False))))

(= (space-program:all-ctors-binder-free-list $terms LNil) True)
(= (space-program:all-ctors-binder-free-list $terms (LCons $p $ps))
   (if (space-program:all-ctors-binder-free $terms $p)
       (space-program:all-ctors-binder-free-list $terms $ps)
       False))

(= (space-program:params-all-simple LNil) True)
(= (space-program:params-all-simple (LCons $p $rest))
   (case $p
     (((psimple $n (tbase $s)) (space-program:params-all-simple $rest))
      ($other False))))

; Extract receiver signature: exactly one single-binder pabs (lambda _ (fvar bodyVar))
; and remaining args linear distinct (fvar k_i) at simple base sorts.
(= (space-program:scan-recv-args LNil LNil $idx $found $keys)
   (case $found
     (((some (AbsSlot $ai $dom $cod $bv))
       (if (or (space-program:names-have-dups $keys) (gslt:member $bv $keys))
           none
           (some (RecvInfo $ai $dom $cod $bv (gslt:reverse $keys)))))
      (none none))))
(= (space-program:scan-recv-args (LCons $p $ps) (LCons $a $as) $idx $found $keys)
   (case (Pair $p $a)
     (((Pair (pabs $po $pn (tarrow (tbase $dom) (tbase $cod))) (lambda $h (fvar $bv)))
       (case $found
         ((none (space-program:scan-recv-args $ps $as (+ $idx 1) (some (AbsSlot $idx $dom $cod $bv)) $keys))
          ((some $dup) none))))
      ((Pair (psimple $kn (tbase $ks)) (fvar $kv))
       (space-program:scan-recv-args $ps $as (+ $idx 1) $found (LCons $kv $keys)))
      ($other none))))
(= (space-program:scan-recv-args LNil (LCons $a $as) $idx $found $keys) none)
(= (space-program:scan-recv-args (LCons $p $ps) LNil $idx $found $keys) none)

; Collect all (subst (fvar bodyVar) arg) at scope depth 0; reject any raw/nested bodyVar or rest splice.
(= (space-program:collect-body-substs $bv $depth $pat)
   (case $pat
     (((subst (fvar $v) $arg)
       (if (== (Key $v) (Key $bv))
           (if (or (not (== $depth 0)) (space-program:pat-mentions-fvar $bv $arg))
               (Err badBody)
               (Ok (LCons $arg LNil)))
           (if (or (space-program:pat-mentions-fvar $bv (fvar $v))
                   (space-program:pat-mentions-fvar $bv $arg))
               (Err badBody)
               (Ok LNil))))
      ((subst $b $arg)
       (if (or (space-program:pat-mentions-fvar $bv $b)
               (space-program:pat-mentions-fvar $bv $arg))
           (Err badBody)
           (Ok LNil)))
      ((fvar $v)
       (if (== (Key $v) (Key $bv)) (Err badBody) (Ok LNil)))
      ((apply $c $args) (space-program:collect-body-substs-list $bv $depth $args))
      ((lambda $h $b) (space-program:collect-body-substs $bv (+ $depth 1) $b))
      ((mlambda $k $ns $b) (space-program:collect-body-substs $bv (+ $depth 1) $b))
      ((coll $k $es none) (space-program:collect-body-substs-list $bv $depth $es))
      ((coll $k $es (some $r)) (Err badBody))
      ($leaf (Ok LNil)))))

(= (space-program:collect-body-substs-list $bv $depth LNil) (Ok LNil))
(= (space-program:collect-body-substs-list $bv $depth (LCons $p $ps))
   (case (space-program:collect-body-substs $bv $depth $p)
     (((Err $e) (Err $e))
      ((Ok $here)
       (case (space-program:collect-body-substs-list $bv $depth $ps)
         (((Err $e2) (Err $e2))
          ((Ok $more) (Ok (gslt:append $here $more)))))))))

(= (space-program:all-same-pat $ref LNil) True)
(= (space-program:all-same-pat $ref (LCons $p $ps))
   (if (== (Key $ref) (Key $p)) (space-program:all-same-pat $ref $ps) False))

(= (space-program:classify-payload-arg $twins $ctx $elemSort $domSort $payloadVar $arg)
   (case $arg
     (((fvar $pv)
       (if (== (Key $pv) (Key $payloadVar))
           (case (gslt:lookup-type $ctx $pv)
             (((some (tbase $psort))
               (if (== (Key $psort) (Key $domSort))
                   (some (PayloadDirect $pv $domSort))
                   none))
              ($other none)))
           none))
      ((apply $q (LCons (fvar $pv) LNil))
       (if (== (Key $pv) (Key $payloadVar))
           (case (space-program:twin-for-name-sort $domSort $twins)
             (((some (SpaceTwin $eq $ns $ps $tq $td))
               (if (and (== (Key $q) (Key $tq)) (== (Key $ps) (Key $elemSort)))
                   (case (gslt:lookup-type $ctx $pv)
                     (((some (tbase $psort))
                       (if (== (Key $psort) (Key $elemSort))
                           (some (PayloadQuote $pv $tq $td))
                           none))
                      ($other none)))
                   none))
              (none none)))
           none))
      ($other none))))

(= (space-program:await-make-template-clean $terms $bag $bodyVar $pat)
   (case $pat
     (((subst (fvar $v) $arg) (== (Key $v) (Key $bodyVar)))
      ((fvar $x) (not (== (Key $x) (Key $bodyVar))))
      ((apply $c (LCons (coll bag $elems none) LNil))
       (if (== (Key $c) (Key $bag))
           (space-program:await-make-template-clean-list $terms $bag $bodyVar $elems)
           False))
      ((apply $c $args)
       (case (gslt:find-rule $c $terms)
         (((some (grule $l $cat $ps $alg $rep))
           (if (space-program:params-all-simple $ps)
               (space-program:await-make-template-clean-list $terms $bag $bodyVar $args)
               False))
          (none False))))
      ((coll bag $elems none)
       (space-program:await-make-template-clean-list $terms $bag $bodyVar $elems))
      ($other False))))

(= (space-program:await-make-template-clean-list $terms $bag $bodyVar LNil) True)
(= (space-program:await-make-template-clean-list $terms $bag $bodyVar (LCons $p $ps))
   (if (space-program:await-make-template-clean $terms $bag $bodyVar $p)
       (space-program:await-make-template-clean-list $terms $bag $bodyVar $ps)
       False))

(= (space-program:remove-one-pat $pat LNil) none)
(= (space-program:remove-one-pat $pat (LCons $m $ms))
   (if (== (Key $pat) (Key $m))
       (some $ms)
       (case (space-program:remove-one-pat $pat $ms)
         (((some $rest) (some (LCons $m $rest)))
          (none none)))))

(= (space-program:partition-reads LNil $make) (Pair LNil $make))
(= (space-program:partition-reads (LCons $t $ts) $make)
   (case (space-program:remove-one-pat $t $make)
     (((some $remMake)
       (let (Pair $restTagged $finalMake) (space-program:partition-reads $ts $remMake)
         (Pair (LCons (Pair True $t) $restTagged) $finalMake)))
      (none
       (let (Pair $restTagged $finalMake) (space-program:partition-reads $ts $make)
         (Pair (LCons (Pair False $t) $restTagged) $finalMake))))))

(= (space-program:render-tagged-lhs $terms $twins $frame LNil)
   (Ok (Pair (Pair LNil LNil) $frame)))
(= (space-program:render-tagged-lhs $terms $twins $frame (LCons (Pair $isRead $t) $ts))
   (case (space-program:render-take-member $terms $twins LNil $frame $t)
     (((Err $e) (Err $e))
      ((Ok (Pair $txt $frame1))
       (case (space-program:render-tagged-lhs $terms $twins $frame1 $ts)
         (((Err $e2) (Err $e2))
          ((Ok (Pair (Pair $readTxts $takeTxts) $frame2))
           (if $isRead
               (Ok (Pair (Pair (LCons $txt $readTxts) $takeTxts) $frame2))
               (Ok (Pair (Pair $readTxts (LCons $txt $takeTxts)) $frame2))))))))))

(= (space-program:try-await-orientation $terms $bag $elemSort $twins $rName $ctx $make $recvPat $msgPat)
   (case (Pair $recvPat $msgPat)
     (((Pair (apply $recvCtor $recvArgs) (apply $msgCtor $msgArgs))
       (if (== (Key $recvCtor) (Key $msgCtor))
           none
           (let* (($persistSplit (space-program:remove-one-pat $recvPat $make))
                  ($persist (case $persistSplit (((some $rm) True) (none False))))
                  ($bodyMake (case $persistSplit (((some $rm) $rm) (none $make)))))
             (case (gslt:find-rule $recvCtor $terms)
               (((some (grule $rl $rcat $rparams $ralg $rrep))
                 (if (not (== (Key $rcat) (Key $elemSort)))
                     none
                     (case (space-program:scan-recv-args $rparams $recvArgs 0 none LNil)
                       ((none none)
                        ((some (RecvInfo $absIdx $domSort $codSort $bodyVar $keyVars))
                         (if (not (== (Key $codSort) (Key $elemSort)))
                             none
                             (if (or (not (space-program:pat-first-order-clean $msgPat))
                                 (or (not (space-program:all-ctors-binder-free $terms $msgPat))
                                 (or (space-program:pat-mentions-ctor $recvCtor $msgPat)
                                 (or (space-program:pat-mentions-fvar $bodyVar $msgPat)
                                     (not (space-program:await-make-template-clean-list $terms $bag $bodyVar $bodyMake))))))
                                 none
                                 (let* (($msgVars (space-program:pat-fvars $msgPat))
                                        ($payloadVars (space-program:filter-out-names $keyVars $msgVars)))
                                   (case $payloadVars
                                     (((LCons $pv LNil)
                                       (case (space-program:collect-body-substs-list $bodyVar 0 $bodyMake)
                                         (((Err $e) none)
                                          ((Ok (LCons $arg0 $restArgs))
                                           (if (space-program:all-same-pat $arg0 $restArgs)
                                               (case (space-program:classify-payload-arg $twins $ctx $elemSort $domSort $pv $arg0)
                                                 (((some $pspec)
                                                   (some (AwaitSpec $rName $recvCtor $persist $recvPat $absIdx $keyVars $msgPat $pspec $bodyVar $bodyMake)))
                                                  (none none)))
                                               none))
                                          ((Ok LNil) none))))
                                      ($otherPv none)))))))))))
                (none none))))))
      ($other none))))

(= (space-program:match-await-candidate $terms $bag $elemSort $twins (SpaceReaction $rName $take $make $rest $ctx))
   (case $take
     (((LCons $pA (LCons $pB LNil))
       (let* (($c1 (space-program:try-await-orientation $terms $bag $elemSort $twins $rName $ctx $make $pA $pB))
              ($c2 (space-program:try-await-orientation $terms $bag $elemSort $twins $rName $ctx $make $pB $pA)))
         (case (Pair $c1 $c2)
           (((Pair (some $spec) none) (some $spec))
            ((Pair none (some $spec)) (some $spec))
            ($ambigOrNone none)))))
      ($other none))))

; Exclusion A: no other reaction consumes/matches recvCtor in its take patterns.
(= (space-program:no-overlapping-consumer $rName $recvCtor LNil) True)
(= (space-program:no-overlapping-consumer $rName $recvCtor (LCons (SpaceReaction $rn $tk $mk $rs $cx) $rest))
   (if (== (Key $rn) (Key $rName))
       (space-program:no-overlapping-consumer $rName $recvCtor $rest)
       (if (space-program:pat-mentions-ctor-list $recvCtor $tk)
           False
           (space-program:no-overlapping-consumer $rName $recvCtor $rest))))

; Exclusion B: no reaction's make builds a noncanonical receiver (non-lambda at absIdx,
; or smuggling a binder-dependent unknown from take into recvCtor).
(= (space-program:take-bound-vars-in $under $pat)
   (case $pat
     (((fvar $x) (if $under (LCons $x LNil) LNil))
      ((apply $c $args) (space-program:take-bound-vars-list $under $args))
      ((lambda $h $b) (space-program:take-bound-vars-in True $b))
      ((mlambda $k $ns $b) (space-program:take-bound-vars-in True $b))
      ((coll $k $es $r) (space-program:take-bound-vars-list $under $es))
      ($leaf LNil))))

(= (space-program:take-bound-vars-list $under LNil) LNil)
(= (space-program:take-bound-vars-list $under (LCons $p $ps))
   (gslt:append (space-program:take-bound-vars-in $under $p)
                (space-program:take-bound-vars-list $under $ps)))

(= (space-program:pat-mentions-any-var LNil $pat) False)
(= (space-program:pat-mentions-any-var (LCons $v $vs) $pat)
   (if (space-program:pat-mentions-fvar $v $pat)
       True
       (space-program:pat-mentions-any-var $vs $pat)))

(= (space-program:pat-list-mentions-any-var $vs LNil) False)
(= (space-program:pat-list-mentions-any-var $vs (LCons $p $ps))
   (if (space-program:pat-mentions-any-var $vs $p)
       True
       (space-program:pat-list-mentions-any-var $vs $ps)))

(= (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $pat)
   (case $pat
     (((apply $c $args)
       (if (== (Key $c) (Key $recvCtor))
           (case (gslt:nth $args $absIdx)
             (((some (lambda $h $body))
               (if (space-program:pat-list-mentions-any-var $boundVars $args)
                   False
                   (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars $args)))
              ($nonLam False)))
           (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars $args)))
      ((lambda $h $b) (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $b))
      ((mlambda $k $ns $b) (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $b))
      ((subst $b $v)
       (and (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $b)
            (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $v)))
      ((coll $k $es $r) (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars $es))
      ($leaf True))))

(= (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars LNil) True)
(= (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars (LCons $p $ps))
   (if (space-program:canonical-recv-uses $recvCtor $absIdx $boundVars $p)
       (space-program:canonical-recv-uses-list $recvCtor $absIdx $boundVars $ps)
       False))

(= (space-program:all-canonical-makers $ownerName $ownerPersist $ownerRecvPat $recvCtor $absIdx LNil) True)
(= (space-program:all-canonical-makers $ownerName $ownerPersist $ownerRecvPat $recvCtor $absIdx (LCons (SpaceReaction $rn $tk $mk $rs $cx) $rest))
   (let* (($bvars (space-program:take-bound-vars-list False $tk))
          ($checkMk (if (and $ownerPersist (== (Key $rn) (Key $ownerName)))
                        (case (space-program:remove-one-pat $ownerRecvPat $mk)
                          (((some $rm) $rm)
                           (none $mk)))
                        $mk)))
     (if (space-program:canonical-recv-uses-list $recvCtor $absIdx $bvars $checkMk)
         (space-program:all-canonical-makers $ownerName $ownerPersist $ownerRecvPat $recvCtor $absIdx $rest)
         False)))

; Exclusion C: no equation acts on elemSort or mentions recvCtor.
(= (space-program:no-eq-on-sort $elemSort LNil) True)
(= (space-program:no-eq-on-sort $elemSort (LCons (SpaceEq $en $es) $rest))
   (if (== (Key $es) (Key $elemSort)) False (space-program:no-eq-on-sort $elemSort $rest)))

(= (space-program:no-eq-mentions-ctor $recvCtor LNil) True)
(= (space-program:no-eq-mentions-ctor $recvCtor (LCons (equation $en $ec $ep $el $er $eb) $rest))
   (if (or (space-program:pat-mentions-ctor $recvCtor $el)
           (space-program:pat-mentions-ctor $recvCtor $er))
       False
       (space-program:no-eq-mentions-ctor $recvCtor $rest)))

(= (space-program:await-spec-admitted $elemSort $equations $eqs $allReacts (AwaitSpec $rn $rc $pers $rpat $ai $kv $mp $ps $bv $mk))
   (and (space-program:no-overlapping-consumer $rn $rc $allReacts)
   (and (space-program:all-canonical-makers $rn $pers $rpat $rc $ai $allReacts)
   (and (space-program:no-eq-on-sort $elemSort $eqs)
        (space-program:no-eq-mentions-ctor $rc $equations)))))

(= (space-program:collect-await-specs-loop $terms $bag $elemSort $twins $equations $eqs $allReacts LNil) LNil)
(= (space-program:collect-await-specs-loop $terms $bag $elemSort $twins $equations $eqs $allReacts (LCons $r $rs))
   (let $tail (space-program:collect-await-specs-loop $terms $bag $elemSort $twins $equations $eqs $allReacts $rs)
     (case (space-program:match-await-candidate $terms $bag $elemSort $twins $r)
       (((some $spec)
         (if (space-program:await-spec-admitted $elemSort $equations $eqs $allReacts $spec)
             (LCons $spec $tail)
             $tail))
        (none $tail)))))

(= (space-program:collect-await-specs $terms $kind $bag $elemSort $twins $equations $eqs $reactions)
   (if (== (Key $kind) (Key homogeneous))
       (space-program:collect-await-specs-loop $terms $bag $elemSort $twins $equations $eqs $reactions $reactions)
       LNil))

(= (space-program:find-await-spec $ctor LNil) none)
(= (space-program:find-await-spec $ctor (LCons (AwaitSpec $rn $rc $pers $rpat $ai $kv $mp $ps $bv $mk) $rest))
   (if (== (Key $ctor) (Key $rc))
       (some (AwaitSpec $rn $rc $pers $rpat $ai $kv $mp $ps $bv $mk))
       (space-program:find-await-spec $ctor $rest)))

(= (space-program:await-reaction-names LNil) LNil)
(= (space-program:await-reaction-names (LCons (AwaitSpec $rn $rc $pers $rpat $ai $kv $mp $ps $bv $mk) $rest))
   (LCons $rn (space-program:await-reaction-names $rest)))

(= (space-program:filter-fixed-reactions $admittedNames LNil) LNil)
(= (space-program:filter-fixed-reactions $admittedNames (LCons (SpaceReaction $rn $tk $mk $rs $cx) $rest))
   (let $tail (space-program:filter-fixed-reactions $admittedNames $rest)
     (if (gslt:member $rn $admittedNames)
         $tail
         (LCons (SpaceReaction $rn $tk $mk $rs $cx) $tail))))

; Split args of a receiver application into (Pair keyActuals absArg) around absIdx.
(= (space-program:split-recv-args $absIdx $idx LNil) (Err (SpaceShapeMismatch nonCanonicalCode $absIdx "receiver arity shorter than binder index")))
(= (space-program:split-recv-args $absIdx $idx (LCons $a $as))
   (if (== $idx $absIdx)
       (Ok (Pair $as $a))
       (case (space-program:split-recv-args $absIdx (+ $idx 1) $as)
         (((Err $e) (Err $e))
          ((Ok (Pair $restKeys $absArg)) (Ok (Pair (LCons $a $restKeys) $absArg)))))))

(= (space-program:zip-key-env LNil LNil) (Ok LNil))
(= (space-program:zip-key-env (LCons $k $ks) (LCons $v $vs))
   (case (space-program:zip-key-env $ks $vs)
     (((Err $e) (Err $e))
      ((Ok $tail) (Ok (LCons ($k $v) $tail))))))
(= (space-program:zip-key-env LNil (LCons $v $vs))
   (Err (SpaceShapeMismatch nonCanonicalCode $v "receiver key arity mismatch")))
(= (space-program:zip-key-env (LCons $k $ks) LNil)
   (Err (SpaceShapeMismatch nonCanonicalCode $k "receiver key arity mismatch")))

(= (space-program:payload-var-of (PayloadDirect $pv $ds)) $pv)
(= (space-program:payload-var-of (PayloadQuote $pv $q $d)) $pv)

(= (space-program:await-slot-of $qName (PayloadDirect $pv $ds)) (AwaitDirectSlot $qName $ds))
(= (space-program:await-slot-of $qName (PayloadQuote $pv $q $d)) (AwaitTwinSlot $qName $q $d))

(= (space-program:render-await-take $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName $pat)
   (case $pat
     (((fvar $x)
       (if (== (Key $x) (Key $payloadVar))
           (Ok $qName)
           (case (gslt:lookup-type $keyEnv $x)
             (((some $actual)
               (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $actual))
              (none (Err (SpaceShapeMismatch notReaction $x "unbound key in await take pattern")))))))
      ((apply $c $args)
       (case (space-program:render-await-take-list $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName $args)
         (((Err $e) (Err $e))
          ((Ok $argTexts) (Ok (space-program:constructor $c $argTexts))))))
      ($other (Err (SpaceShapeMismatch notReaction $pat "the awaited member needs a focus"))))))

(= (space-program:render-await-take-list $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName LNil) (Ok LNil))
(= (space-program:render-await-take-list $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName (LCons $p $ps))
   (case (space-program:render-await-take $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName $p)
     (((Err $e) (Err $e))
      ((Ok $t)
       (case (space-program:render-await-take-list $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $payloadVar $qName $ps)
         (((Err $e2) (Err $e2))
          ((Ok $ts) (Ok (LCons $t $ts)))))))))

(= (space-program:render-await-make $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $pat)
   (case $pat
     (((subst (fvar $v) $arg)
       (if (== (Key $v) (Key $bodyVar))
           (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $innerScope $awaitSpecs $bodyPat)
           (Err (SpaceShapeMismatch notReaction $v "unexpected substitution in await make"))))
      ((fvar $x)
       (if (== (Key $x) (Key $payloadVar))
           (Ok $qName)
           (case (gslt:lookup-type $keyEnv $x)
             (((some $actual)
               (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $actual))
              (none (Err (SpaceShapeMismatch notReaction $x "unbound variable in await make")))))))
      ((apply $c (LCons (coll bag $elems none) LNil))
       (if (== (Key $c) (Key $bag))
           (case (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $elems)
             (((Err $e) (Err $e))
              ((Ok $elemTexts) (Ok (space-program:render-bag-call $kind $bag $elemTexts)))))
           (space-program:render-await-make-apply $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $c (LCons (coll bag $elems none) LNil))))
      ((apply $c $args)
       (space-program:render-await-make-apply $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $c $args))
      ((coll bag $elems none)
       (case (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $elems)
         (((Err $e) (Err $e))
          ((Ok $elemTexts) (Ok (space-program:render-bag-call $kind $bag $elemTexts))))))
      ($other (Err (SpaceShapeMismatch notReaction $pat "the result of the waiting rule needs a focus"))))))

(= (space-program:render-await-make-apply $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $c $args)
   (case (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $args)
     (((Err $e) (Err $e))
      ((Ok $argTexts) (Ok (space-program:constructor $c $argTexts))))))

(= (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat LNil) (Ok LNil))
(= (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat (LCons $m $ms))
   (case (space-program:render-await-make $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $m)
     (((Err $e) (Err $e))
      ((Ok $t)
       (case (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $payloadVar $qName $bodyVar $bodyPat $ms)
         (((Err $e2) (Err $e2))
          ((Ok $ts) (Ok (LCons $t $ts)))))))))

(= (space-program:render-await-receiver $terms $kind $bag $twins $mode $frame $scope $awaitSpecs (AwaitSpec $rn $rc $persist $rpat $absIdx $keyVars $msgPat $payloadSpec $bodyVar $makeMembers) $args)
   (case (space-program:split-recv-args $absIdx 0 $args)
     (((Err $e) (Err $e))
      ((Ok (Pair $keyActuals $absArg))
       (case $absArg
         (((lambda $h $bodyPat)
           (case (space-program:zip-key-env $keyVars $keyActuals)
             (((Err $e2) (Err $e2))
              ((Ok $keyEnv)
               (let* (($qIdx (space-program:scope-var-count $scope))
                      ($qName (format-args "x{}" ($qIdx)))
                      ($pv (space-program:payload-var-of $payloadSpec))
                      ($slot (space-program:await-slot-of $qName $payloadSpec))
                      ($innerScope (LCons (SpaceBinder $h $slot) $scope))
                      ($kw (if $persist "whenever" "await")))
                 (case (space-program:render-await-take $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $keyEnv $pv $qName $msgPat)
                   (((Err $e3) (Err $e3))
                    ((Ok $takeText)
                     (case (space-program:render-await-make-list $terms $kind $bag $twins $mode $frame $scope $innerScope $awaitSpecs $keyEnv $pv $qName $bodyVar $bodyPat $makeMembers)
                       (((Err $e4) (Err $e4))
                        ((Ok $makeTexts)
                         (let* (($takeClause (space-program:format-call "take" (LCons $takeText LNil)))
                                ($makeClause (space-program:format-call "make" $makeTexts))
                                ($clausesText (space-program:format-call "clauses" (LCons $takeClause (LCons $makeClause LNil))))
                                ($absText (space-program:wrap-parens (str:concat $qName (str:concat ". " $clausesText)))))
                           (Ok (space-program:format-call $kw (LCons $absText LNil)))))))))))))))
          ($nonLam (Err (SpaceShapeMismatch nonCanonicalCode $rc "receiver abstraction argument is not a canonical lambda")))))))))

(= (space-program:render-make-term $terms $kind $bag $twins $mode $frame $scope $pat)
   (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope LNil $pat))

(= (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $pat)
   (let $norm (space-program:normalize-retractions $twins $pat)
     (space-program:render-make-norm-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $norm)))

(= (space-program:render-capture $frame $scope $x)
   (case (gslt:lookup-type $frame $x)
     ((none (Ok (space-program:var-token $x)))
      ((some (SpaceCapture $deps $taken))
       (case (space-program:slots-at $x $deps $scope)
         ((none (Err (SpaceShapeMismatch notReaction $x "missing binder argument at a use")))
          ((some $slots)
           (if (space-program:scopes-compatible $taken $slots)
               (Ok (space-program:applied-name $x $slots))
               (Err (SpaceShapeMismatch notReaction $x
                      "a binder-dependent unknown is used under an incompatible binder scope"))))))))))

(= (space-program:render-make-norm-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $pat)
   (case $pat
     (((fvar $x) (space-program:render-capture $frame $scope $x))
      ((bvar $i)
       (case (space-program:bvar-primary $scope $i)
         (((some $bname) (Ok $bname))
          (none (Err (SpaceShapeMismatch notReaction $i "unbound de Bruijn index in made member"))))))
      ((subst (fvar $p) $arg)
       (case (gslt:lookup-type $frame $p)
         (((some (SpaceCapture $deps (LCons $slot LNil)))
           (case (space-program:render-subst-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $slot $arg)
             (((Err $e) (Err $e))
              ((Ok $sargs)
               (let $vtok (space-program:var-token $p)
                 (Ok (space-program:format-call "@apply" (LCons $vtok $sargs))))))))
          ((some (SpaceCapture $deps LNil)) (Ok (space-program:var-token $p)))
          ($otherSlot
           (Err (SpaceShapeMismatch notReaction $p
                  "substitution in a made member does not match a single abstraction unknown"))))))
      ((apply $c (LCons (bvar $i) LNil))
       (case (space-program:bvar-twin-for-drop $scope $c $i)
         (((some $twinVar) (Ok $twinVar))
          (none (space-program:render-make-apply-or-await $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c (LCons (bvar $i) LNil))))))
      ((apply $c (LCons (coll bag $elems none) LNil))
       (if (== (Key $c) (Key $bag))
           (case (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $elems)
             (((Err $e) (Err $e))
              ((Ok $elemTexts)
               (Ok (space-program:render-bag-call $kind $bag $elemTexts)))))
           (if (space-program:is-collection-carrier $terms $c)
               (Err (SpaceShapeMismatch notReaction $c "non-space-bag collection literal inside made member"))
               (space-program:render-make-apply-or-await $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c (LCons (coll bag $elems none) LNil)))))
      ((apply $c $args)
       (space-program:render-make-apply-or-await $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c $args))
      ((coll bag $elems none)
       (case (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $elems)
         (((Err $e) (Err $e))
          ((Ok $elemTexts)
           (Ok (space-program:render-bag-call $kind $bag $elemTexts))))))
      ((coll $k $elems (some $r))
       (Err (SpaceShapeMismatch notReaction $r "the result splices a collection remainder")))
      ($other
       (Err (SpaceShapeMismatch notReaction $pat "the constructed member needs a focus"))))))

(= (space-program:render-make-apply-or-await $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c $args)
   (case (space-program:find-await-spec $c $awaitSpecs)
     (((some $aspec)
       (space-program:render-await-receiver $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $aspec $args))
      (none
       (space-program:render-make-apply-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c $args)))))

(= (space-program:render-drop-pair-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $drop $argPat)
   (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $argPat)
     (((Err $e) (Err $e))
      ((Ok $argText)
       (let $dropText (space-program:constructor $drop (LCons $argText LNil))
         (Ok (LCons $argText (LCons $dropText LNil))))))))

(= (space-program:render-subst-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $slot $argPat)
   (case $slot
     (((TwinSlot $x0 $x1 $ns $ps $quote $drop)
       (case $argPat
         (((apply $q (LCons $inner LNil))
           (if (== (Key $q) (Key $quote))
               (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $inner)
                 (((Err $e) (Err $e))
                  ((Ok $innerText)
                   (let* (($qText (space-program:constructor $quote (LCons $innerText LNil)))
                          ($twinText (if (== (Key $mode) (Key reflective))
                                         $innerText
                                         (space-program:constructor $drop (LCons $qText LNil)))))
                     (Ok (LCons $qText (LCons $twinText LNil)))))))
               (space-program:render-drop-pair-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $drop $argPat)))
          ($otherArg
           (space-program:render-drop-pair-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $drop $argPat)))))
      ((SingleSlot $x0 $ds)
       (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $argPat)
         (((Err $e) (Err $e))
          ((Ok $argText) (Ok (LCons $argText LNil)))))))))

(= (space-program:render-make-apply-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $c $args)
   (case (gslt:find-rule $c $terms)
     (((some (grule $l $cat $params $alg $rep))
       (case (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $params $args)
         (((Err $e) (Err $e))
          ((Ok $argTexts) (Ok (space-program:constructor $c $argTexts))))))
      (none (Err (SpaceShapeMismatch notReaction $c "undeclared constructor in made member"))))))

(= (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs LNil LNil) (Ok LNil))
(= (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs (LCons $param $params) (LCons $arg $args))
   (case (Pair $param $arg)
     (((Pair (pabs $po $pn (tarrow (tbase $domSort) (tbase $codSort))) (lambda $h $body))
       (let* (($slot (space-program:open-slot $twins $domSort $scope))
              ($innerScope (LCons (SpaceBinder $h $slot) $scope)))
         (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $innerScope $awaitSpecs $body)
           (((Err $e) (Err $e))
            ((Ok $bodyText)
             (let $absText (space-program:wrap-slot $slot $bodyText)
               (case (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $params $args)
                 (((Err $e2) (Err $e2))
                  ((Ok $restTexts) (Ok (LCons $absText $restTexts)))))))))))
      ((Pair (psimple $pn (tcoll $k $elem)) (coll $ck $elems $rest))
       (Err (SpaceShapeMismatch notReaction $pn "non-space-bag collection literal inside made member")))
      ($other
       (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $arg)
         (((Err $e) (Err $e))
          ((Ok $argText)
           (case (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $params $args)
             (((Err $e2) (Err $e2))
              ((Ok $restTexts) (Ok (LCons $argText $restTexts))))))))))))
(= (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs LNil (LCons $a $as))
   (Err (SpaceShapeMismatch notReaction $a "arity mismatch in made member")))
(= (space-program:render-make-args-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs (LCons $p $ps) LNil)
   (Err (SpaceShapeMismatch notReaction $p "arity mismatch in made member")))

(= (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs LNil) (Ok LNil))
(= (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs (LCons $m $ms))
   (case (space-program:render-make-term-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $m)
     (((Err $e) (Err $e))
      ((Ok $txt)
       (case (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame $scope $awaitSpecs $ms)
         (((Err $e2) (Err $e2))
          ((Ok $txts) (Ok (LCons $txt $txts)))))))))

; ---- rule formatting ----

(= (space-program:format-rule $name $takeTexts $makeTexts)
   (space-program:format-tested-with-reads $name LNil $takeTexts LNil $makeTexts))

; Each source negation is a separate test, not the negation of a conjunction.
(= (space-program:absence-clauses LNil $end) $end)
(= (space-program:absence-clauses (LCons $test $tests) $end)
   (LCons (space-program:format-call "absent" (LCons $test LNil))
          (space-program:absence-clauses $tests $end)))

(= (space-program:format-tested $name $takeTexts $tests $makeTexts)
   (space-program:format-tested-with-reads $name LNil $takeTexts $tests $makeTexts))

(= (space-program:format-tested-with-reads $name $readTexts $takeTexts $tests $makeTexts)
   (let* (($makeClause (space-program:format-call "make" $makeTexts))
          ($tail0 (space-program:absence-clauses $tests (LCons $makeClause LNil)))
          ($tail1 (if (space-program:is-nil $takeTexts)
                      $tail0
                      (LCons (space-program:format-call "take" $takeTexts) $tail0)))
          ($tail2 (if (space-program:is-nil $readTexts)
                      $tail1
                      (LCons (space-program:format-call "read" $readTexts) $tail1))))
     (space-program:format-call "transform" (LCons $name $tail2))))

(= (space-program:compile-reaction-with $terms $kind $bag $twins $mode $awaitSpecs (SpaceReaction $rName $take $make $source $ctx))
   (let* (($tests (case $source (((WholeInput $tail $patterns $seen) $patterns) ($plain LNil))))
          ($parts (if (space-program:is-nil $tests) LNil (LCons (place:reads 0 $tests) LNil)))
          ((Pair $taggedLhs $remMake) (space-program:partition-reads $take $make))
          ($initial (SpaceTakes (space-program:take-places $take $remMake $parts) LNil)))
     (case (space-program:render-tagged-lhs $terms $twins $initial $taggedLhs)
       (((Err $e) (Err $e))
        ((Ok (Pair (Pair $readTexts $takeTexts) (SpaceTakes $places $frame)))
         (case (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame LNil $awaitSpecs $tests)
           (((Err $e2) (Err $e2))
            ((Ok $testTexts)
             (case (space-program:render-make-list-with $terms $kind $bag $twins $mode $frame LNil $awaitSpecs $remMake)
               (((Err $e3) (Err $e3))
                ((Ok $makeTexts)
                 (Ok (space-program:format-tested-with-reads $rName $readTexts $takeTexts $testTexts $makeTexts)))))))))))))

(= (space-program:compile-reactions-with $terms $kind $bag $twins $mode $awaitSpecs LNil) (Ok LNil))
(= (space-program:compile-reactions-with $terms $kind $bag $twins $mode $awaitSpecs (LCons $r $rs))
   (case (space-program:compile-reaction-with $terms $kind $bag $twins $mode $awaitSpecs $r)
     (((Err $e) (Err $e))
      ((Ok $line)
       (case (space-program:compile-reactions-with $terms $kind $bag $twins $mode $awaitSpecs $rs)
         (((Err $e2) (Err $e2))
          ((Ok $more) (Ok (LCons $line $more)))))))))

(= (space-program:compile-reaction $terms $kind $bag $twins $mode $r)
   (space-program:compile-reaction-with $terms $kind $bag $twins $mode LNil $r))

(= (space-program:compile-reactions $terms $kind $bag $twins $mode $rs)
   (space-program:compile-reactions-with $terms $kind $bag $twins $mode LNil $rs))

(= (space-program:reaction-names LNil) LNil)
(= (space-program:reaction-names (LCons (SpaceReaction $rn $tk $mk $rs $cx) $rest))
   (LCons $rn (space-program:reaction-names $rest)))

(= (space-program:fresh-rule-name $base $used)
   (if (gslt:member $base $used)
       (space-program:fresh-rule-name (str:concat "space_" $base) $used)
       $base))

(= (space-program:normal-cancel-decls LNil) LNil)
(= (space-program:normal-cancel-decls (LCons (SpaceTwin $eq $ns $ps $q $d) $rest))
   (let* (($inner (space-program:constructor $d (LCons "$x" LNil)))
          ($lhs (space-program:constructor $q (LCons $inner LNil)))
          ($decl (space-program:format-call "normal-cancel" (LCons $lhs (LCons "$x" LNil)))))
     (LCons $decl (space-program:normal-cancel-decls $rest))))

(= (space-program:normal-carrier-decl $bag $unit)
   (case $unit
     (((some $u)
       (let* (($uCall (space-program:constructor $u LNil))
              ($uOpt (space-program:format-call "unit" (LCons $uCall LNil))))
         (space-program:format-call "normal-carrier"
           (LCons (space-program:label $bag) (LCons "bag" (LCons "flatten" (LCons $uOpt (LCons "open" LNil))))))))
      (none
       (space-program:format-call "normal-carrier"
         (LCons (space-program:label $bag) (LCons "bag" (LCons "flatten" (LCons "open" LNil)))))))))

(= (space-program:housekeeping-rules $usedNames $bag $unit)
   (let* (($heatName (space-program:fresh-rule-name "heat" $usedNames))
          ($clearBagName (space-program:fresh-rule-name "clearBag" (LCons $heatName $usedNames)))
          ($clearUnitName (space-program:fresh-rule-name "clearUnit" (LCons $clearBagName (LCons $heatName $usedNames))))
          ($heatTake (space-program:constructor $bag (LCons "(cons $first $rest)" LNil)))
          ($heatRest (space-program:constructor $bag (LCons "$rest" LNil)))
          ($heatRule (space-program:format-rule $heatName (LCons $heatTake LNil)
                       (LCons "$first" (LCons $heatRest LNil))))
          ($clearBagTake (space-program:constructor $bag (LCons "(nil)" LNil)))
          ($clearBagRule (space-program:format-rule $clearBagName (LCons $clearBagTake LNil) LNil)))
     (case $unit
       (((some $u)
         (let* (($unitTake (space-program:constructor $u LNil))
                ($clearUnitRule (space-program:format-rule $clearUnitName (LCons $unitTake LNil) LNil)))
           (LCons $heatRule (LCons $clearBagRule (LCons $clearUnitRule LNil)))))
        (none
         (LCons $heatRule (LCons $clearBagRule LNil)))))))

; ---- top-level compilation entry points ----

(= (space-program:await-specs-for $mode $shape $lang)
   (if (== (Key $mode) (Key reflective-await))
       (let* (((language $lname $types $terms $equations $rewrites) $lang)
              ((SpaceShape $kind $bagSort $elemSort $bag $unit $reactions $congs $eqs $twins) $shape))
         (space-program:collect-await-specs $terms $kind $bag $elemSort $twins $equations $eqs $reactions))
       LNil))

(= (space-program:compile-language $mode $lang)
   (space-program:compile-declared $mode $lang LNil))

(= (space-program:compile-declared $mode $lang $items)
   (let (language $lname $types $terms $equations $rewrites) $lang
     (case (space-program:recognize-with $lang $items)
       (((Err $ref) $ref)
        ((Ok $shape)
         (let* (((SpaceShape $kind $bagSort $elemSort $bag $unit $reactions $congs $eqs $twins) $shape)
                ($inhabited (space-program:inhabited-sorts $terms)))
           (case (space-program:only-composition $bag $terms)
             (((some $badC)
               (SpaceShapeMismatch nonCompositionCollection $badC
                 "a constructor other than the space bag takes a collection parameter"))
              (none
               (if (not (gslt:member $elemSort $inhabited))
                   (SpaceShapeMismatch emptySort $elemSort
                     "the space member sort has no closed term")
                   (case (space-program:check-reaction-sorts $inhabited $reactions)
                     (((Err $ref2) $ref2)
                      ((Ok $u1)
                       (case (space-program:check-direct-equations (space-program:twin-eq-names $twins) $eqs)
                         (((Err $ref3) $ref3)
                          ((Ok $u2)
                           (case (space-program:check-unique-twin-sorts LNil $twins)
                             (((Err $ref3b) $ref3b)
                              ((Ok $u2b)
                               (let* (($awaitSpecs (space-program:await-specs-for $mode $shape $lang))
                                      ($fixedReacts (space-program:filter-fixed-reactions
                                                      (space-program:await-reaction-names $awaitSpecs)
                                                      $reactions))
                                      ($emitMode (if (== (Key $mode) (Key reflective-await)) reflective $mode)))
                                 (case (space-program:compile-reactions-with $terms $kind $bag $twins $emitMode $awaitSpecs $fixedReacts)
                                   (((Err $ref4) $ref4)
                                    ((Ok $reactionLines)
                                     (let* (($header (LCons "(step one)" (LCons "(space multiset)" LNil)))
                                            ($opens (space-program:opens-input $kind))
                                            ($decls (if $opens
                                                        (gslt:append (space-program:normal-cancel-decls $twins)
                                                          (LCons (space-program:normal-carrier-decl $bag $unit) LNil))
                                                        LNil))
                                            ($allRules (if $opens
                                                           $reactionLines
                                                           (let* (($used (space-program:reaction-names $reactions))
                                                                  ($houseLines (space-program:housekeeping-rules $used $bag $unit)))
                                                             (gslt:append $reactionLines $houseLines))))
                                            ($bodyLines (gslt:append $decls $allRules))
                                            ($text (str:concat (space-program:join-lines (gslt:append $header $bodyLines)) "\n")))
                                       (SpaceCompiled $shape $allRules $text)))))))))))))))))))))))))

(= (space-program:compile-theory $mode $path $theory)
   (case (space-program:read-source $path $theory)
     (((SpaceReading $lang $items) (space-program:compile-declared $mode $lang $items))
      ((gslt:invalid $why $what) (SpaceShapeMismatch readError $what $why)))))

(= (space-program:compile $path) (space-program:compile-theory reflective $path ""))

; ---- generic term encoder for initial states ----
; Encodes a parsed Pattern (from gslt:read-term) into the derived space-program signature:
; normalizes retraction equations, lowers homogeneous bags to (<bag> e1 e2 ...)
; (or flat bags to (<bag> (cons ... (nil)))), and opens twin/single binders
; (or reflective-await receivers) consistently with the derived rules.

(= (space-program:encode-pattern-for $mode $shape $lang $pat)
   (let* (((language $lname $types $terms $equations $rewrites) $lang)
          ((SpaceShape $kind $bagSort $elemSort $bag $unit $reactions $congs $eqs $twins) $shape)
          ($awaitSpecs (space-program:await-specs-for $mode $shape $lang))
          ($emitMode (if (== (Key $mode) (Key reflective-await)) reflective $mode)))
     (space-program:render-make-term-with $terms $kind $bag $twins $emitMode LNil LNil $awaitSpecs $pat)))

(= (space-program:encode-pattern $shape $lang $pat)
   (space-program:encode-pattern-for reflective $shape $lang $pat))

(= (space-program:encode-term-with-mode $mode $reader $shape $lang $text)
   (case (gslt:read-term $reader $lang $text)
     (((gslt:invalid $why $what) (Err (SpaceShapeMismatch termParseError $what $why)))
      ($pat (space-program:encode-pattern-for $mode $shape $lang $pat)))))

(= (space-program:encode-term-with $reader $shape $lang $text)
   (space-program:encode-term-with-mode reflective $reader $shape $lang $text))

(= (space-program:encode-term $shape $lang $text)
   (let $reader (gslt:pattern-reader)
     (space-program:encode-term-with $reader $shape $lang $text)))

(= (space-program:encode-terms-with-mode $mode $reader $shape $lang LNil) (Ok LNil))
(= (space-program:encode-terms-with-mode $mode $reader $shape $lang (LCons $t $ts))
   (case (space-program:encode-term-with-mode $mode $reader $shape $lang $t)
     (((Err $e) (Err $e))
      ((Ok $atom)
       (case (space-program:encode-terms-with-mode $mode $reader $shape $lang $ts)
         (((Err $e2) (Err $e2))
          ((Ok $more) (Ok (LCons $atom $more)))))))))

(= (space-program:encode-terms-with $reader $shape $lang $ts)
   (space-program:encode-terms-with-mode reflective $reader $shape $lang $ts))

(= (space-program:encode-terms-for $mode $shape $lang $terms)
   (if (space-program:is-nil $terms)
       (Ok LNil)
       (let $reader (gslt:pattern-reader)
         (space-program:encode-terms-with-mode $mode $reader $shape $lang $terms))))

(= (space-program:encode-terms $shape $lang $terms)
   (space-program:encode-terms-for reflective $shape $lang $terms))

(= (space-program:compile-with-terms $mode $path $theory $termTexts)
   (case (space-program:read-source $path $theory)
     (((SpaceReading $lang $items)
       (case (space-program:compile-declared $mode $lang $items)
         (((SpaceCompiled $shape $rules $text)
           (case (space-program:encode-terms-for $mode $shape $lang $termTexts)
             (((Err $e) $e)
              ((Ok $atoms)
               (let $body (if (space-program:is-nil $atoms)
                              $text
                              (str:concat $text (str:concat (space-program:join-lines $atoms) "\n")))
                 (SpaceCompiled $shape $rules $body))))))
          ($mismatch $mismatch))))
      ((gslt:invalid $why $what) (SpaceShapeMismatch readError $what $why)))))
