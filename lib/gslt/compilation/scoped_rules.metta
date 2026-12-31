; A written premise address is stable even if the input planner moves
; a call. Equal calls are scheduled in their original relative order.
; Select the same occurrence among equals, including inside member tests.
(= (input:earlier $call $n LNil) 0)
(= (input:earlier $call $n (LCons $p $ps))
   (if (== $n 0) 0
       (+ (if (gslt:same $p $call) 1 0) (input:earlier $call (- $n 1) $ps))))
(= (input:position $call $rank $k LNil) none)
(= (input:position $call $rank $k (LCons $p $ps))
   (if (gslt:same $p $call)
       (if (== $rank 0) (some $k) (input:position $call (- $rank 1) (+ $k 1) $ps))
       (input:position $call $rank (+ $k 1) $ps)))

(= (input:at $premise $depth $i)
   (if (> $depth 0)
       (case $premise
         (((allof $_ $_1 $body) (input:at $body (- $depth 1) $i)) ($other none)))
       (case $premise
         (((fresh $_ $subject) (gslt:nth (LCons $subject LNil) $i))
          ((query $_ $args) (gslt:nth $args $i))
          ((step $a $b) (gslt:nth (LCons $a (LCons $b LNil)) $i))
          ((path $a $b) (gslt:nth (LCons $a (LCons $b LNil)) $i))
          ((scoped $_ $_1 $a $b) (gslt:nth (LCons $a (LCons $b LNil)) $i))
          ((scoped-path $_ $_1 $_2 $a $b) (gslt:nth (LCons $a (LCons $b LNil)) $i))
          ($other none)))))

(= (input:address $source $calls $name $k $depth $i $path)
   (case (gslt:nth $source $k)
     (((some $call)
       (case (input:at $call $depth $i)
         (((some $pattern)
           (if (gslt:same (gslt:occurrence-name-at $pattern $path) (some $name))
               (input:position $call (input:earlier $call $k $source) 0 $calls)
               none))
          (none none))))
      (none none))))

(= (input:plan $source $calls $deps LNil) LNil)
(= (input:plan $source $calls $deps (LCons $occ $rest))
   (let $tail (input:plan $source $calls $deps $rest)
     (case (gslt:bad-in $tail)
       (((some $bad) $bad)
        (none (case $occ
       (((occurrence $name (written-site $k $depth $i) $path $args)
         (case ((input:address $source $calls $name $k $depth $i $path)
                (gslt:dependencies? (spec $deps LNil) $name))
           ((((some $j) (some $types))
             (if (and (== (gslt:length $args) (gslt:length $types))
                      (== (gslt:occurrences-at $name (input-site $j $i) $path $tail) LNil))
                 (LCons (occurrence $name (input-site $j $i) $path $args) $tail)
                 (gslt:bad "an occurrence needs one argument per dependency at a unique site" $occ)))
            ($other (gslt:bad "the occurrence does not name a variable at that premise position" $occ)))))
        ($endpoint (LCons $endpoint $tail)))))))))

; Separate the inputs, which are checked by the formation of each
; operand, from the two endpoints, which have their own formation maps.
(= (input:prepared none $source $calls) none)
(= (input:prepared (spec $deps $occ) $source $calls)
   (spec $deps (input:plan $source $calls $deps $occ)))
(= (input:endpoints LNil) LNil)
(= (input:endpoints (LCons $occ $rest))
   (let $tail (input:endpoints $rest)
     (case $occ
       (((occurrence $_ (written-site $_1 $_2 $_3) $_4 $_5) $tail)
        ($endpoint (LCons $endpoint $tail))))))

(= (input:spine $origin $bindings $side $path $name $sorts $depth)
   (case ($origin $side)
     ((((spec $deps $sites) (gslt:operand (LCons (site $_ (input-site $k $i) $_1 $_2) $_3) $_4 $_5))
       (case (gslt:occurrences-at $name (input-site $k $i) $path $sites)
         (((LCons $args LNil) (some $args))
          (LNil (if (== $sorts LNil) (some LNil) none))
          ($ambiguous none))))
      ($inferred (gslt:operand-spine $bindings $side $path $name $sorts $depth)))))

; Endpoint sites agree on a single telescope. A premise can also bind a
; value of its own, in which case its capture site supplies the depth.
(= (gslt:premise-dependencies $rule $name)
   (case $rule
     (((rewrite $label $types $premises $left $right (inputs $origin $bindings))
       (case (gslt:premise-dependencies (rewrite $label $types $premises $left $right $origin) $name)
         (((some $declared) (some $declared))
          (none (case (gslt:find-binding $name $bindings)
             (((some (binding $n $names $sorts $type)) (some $sorts)) (none none)))))))
      ((rewrite $label $types $premises $left $right (spec $deps $occurrences))
       (if (or (not (== (gslt:capture-depth $name 0 $left) none))
               (not (== (gslt:capture-depth $name 0 $right) none)))
           (gslt:dependencies? (spec $deps $occurrences) $name)
           none))
      ($other none))))

; Argument paths count from the root of their own field. Resolve written
; names here, before choosing fresh spellings for printed binders.
(= (gslt:site-scope $path LNil) none)
(= (gslt:site-scope $path (LCons (site $n $side $at $names) $rest))
   (if (== $at $path) (some $names) (gslt:site-scope $path $rest)))

(= (gslt:operand-spine $bindings $side $path $name $sorts $depth)
   (let $standard (gslt:spine-at $depth (some (gslt:length $sorts)))
     (case $side
       (((gslt:operand $sites $mask $labels)
         (case ((gslt:find-binding $name $bindings) (gslt:site-scope $path $sites))
           ((((some (binding $n $deps $types $result)) (some $own))
             (if (== $types $sorts) (gslt:arguments-at $mask $name $deps (gslt:append $own $labels)) $standard))
            ($other $standard))))
        ($other $standard)))))

(= (gslt:transform-spine $rule $side $path $name $depth)
   (case $rule
     ((inference (some LNil))
      ((rewrite $label $types $premises $left $right none)
       (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises))))
      ((rewrite $label $types $premises $left $right (spec $deps $occurrences))
       (if (== $side premise)
           ; A checked input may occur only in a premise. Its declared
           ; telescope still determines the arguments at this depth.
           (case (gslt:dependencies? (spec $deps $occurrences) $name)
             (((some $sorts) (gslt:spine-at $depth (some (gslt:length $sorts))))
              (none (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises))))))
           (gslt:arguments? $rule (spec $deps $occurrences) $name $side $path)))
      ((rewrite $label $types $premises $left $right (inputs $origin $bindings))
       (case (gslt:premise-dependencies $rule $name)
         (((some $sorts) (input:spine $origin $bindings $side $path $name $sorts $depth))
          (none (gslt:spine-at $depth (gslt:capture-depth $name 0 (gslt:capture-sites-of $left $premises)))))))
      ($other none))))

; A variable is written with its own name, which contains no character
; that ends a word of the native text. A name that no page can contain is
; written with the numbers of its characters.
(= (gslt:transform-metavariable $name)
   (if (if (== $name "") False (gslt:display-name $name))
       (format-args "${}" ($name))
       (let $points (str:codepoint-values $name)
         (gslt:formatted "$!{}" ((str:join "_" (map-atom $points $point (repr $point))))))))

; (gslt:operand SITES MASK LABELS) is a term of a premise: its variables
; below their own binders, the exclusions, and the binders around it.
(= (gslt:in-premise $side) (case $side ((premise True) ((gslt:operand $_ $_2 $_3) True) ($_4 False))))

(= (gslt:transform-variable object $side $scope $path $name) (token (repr $name)))
(= (gslt:transform-variable inference $side $scope $path $name) (token (format-args "${}" ($name))))
(= (gslt:transform-variable (formed inference $annotations) $side $scope $path $name)
   (gslt:transform-variable inference $side $scope $path $name))
(= (gslt:free-object $type $name)
   (form (LCons (token (gslt:format "(Free {})" (gslt:transform-type $type)))
                (LCons (token (repr $name)) LNil))))
(= (gslt:transform-variable (formed object $annotations) $side $scope $path $name)
   (case (gslt:lookup-type $annotations $path)
     (((some (FreeSort $type $bound)) (gslt:free-object $type $name))
      ($other (gslt:bad "missing free-name formation" $name)))))
(= (gslt:transform-variable (formed (schema $rule) $annotations) $side $scope $path $name)
   (if (gslt:in-premise $side)
       (case (gslt:premise-dependencies $rule $name)
         (((some $sorts)
           (case ((gslt:lookup-type $annotations $path) (gslt:transform-spine $rule $side $path $name (gslt:length $scope)))
             ((((some (FreeSort $type $bound)) (some $args))
               (if (== (gslt:dedup $args) $args)
                   (if (gslt:arguments-typed $bound $args $sorts)
                       (gslt:transform-variable (schema $rule) $side $scope $path $name)
                       (gslt:bad "a premise binder argument has the wrong sort" ($name $path)))
                   (gslt:bad "a variable of a premise stands below two binders of the same name" ($name $path))))
              ($other (gslt:bad "a premise needs a formed binding occurrence" ($name $path))))))
          (none (gslt:transform-variable (schema $rule) $side $scope $path $name))))
       (gslt:transform-variable (schema $rule) $side $scope $path $name)))
(= (gslt:transform-variable (formed (lexical $parameter $binder $depth $locals $parent) $annotations) $side $scope $path $name)
   (gslt:lexical-variable $parameter $binder $depth $locals (formed $parent $annotations) $side $scope $path $name))
(= (gslt:transform-variable (lexical $parameter $binder $depth $locals $parent) $side $scope $path $name)
   (gslt:lexical-variable $parameter $binder $depth $locals $parent $side $scope $path $name))
(= (gslt:lexical-variable $parameter $binder $depth $locals $parent $side $scope $path $name)
   (if (== $parameter $name) (token $binder)
     (let $shared (gslt:transform-variable $parent $side $scope $path $name)
       (case (gslt:lookup-type $locals $name)
         (((some (gslt:local-field $own)) (token $own))
          ((some $own) (gslt:private-variable $own $scope $depth $name $shared))
          (none $shared))))))
; The words for the values of a member. They contain the name of the
; member, and in a further test of the rule the number of the tests
; before it, so that no two tests share a word.
(= (gslt:private-tokens $test $member $index LNil) LNil)
(= (gslt:private-tokens $test $member $index (LCons $name $names))
   (LCons ($name (gslt:formatted "$!{}{}_{}" ((if (== $test 0) "" $test) $member $index)))
     (gslt:private-tokens $test $member (+ $index 1) $names)))
(= (gslt:member-tests LNil) 0)
(= (gslt:member-tests (LCons $call $calls))
   (let $more (gslt:member-tests $calls)
     (case $call (((allof $_ $_2 $_3) (+ $more 1)) ($_4 $more)))))
(= (gslt:variable-token $schema $name)
   (case $schema
     (((schema $rule) (gslt:transform-metavariable $name))
      ((lexical $parameter $binder $depth $locals $parent)
       (case (gslt:lookup-type $locals $name)
         (((some (gslt:local-field $own)) $own)
          ((some $own) $own)
          (none (gslt:variable-token $parent $name))))))))
; A name that only one member test uses has a value for each member. The
; value is chosen where the test runs, so it can contain all binders
; around the test. A binder inside the test is an argument.
(= (gslt:private-variable $own $scope $depth $name $shared)
   (case $shared
     (((token $_) (gslt:private-value $own $scope $depth $name @apply LNil))
      ((form (LCons $head (LCons $_ $arguments)))
       (gslt:private-value $own $scope $depth $name $head $arguments))
      ($bad $bad))))
(= (gslt:private-value $own $scope $depth $name $head $arguments)
   (let ($inside $around) (gslt:cut (- (gslt:length $arguments) $depth) $arguments)
     (if (== $around (gslt:tokens (gslt:after (- (gslt:length $scope) $depth) $scope)))
         (if (== $inside LNil) (token $own) (form (LCons $head (LCons (token $own) $inside))))
         (gslt:bad "a value for each member cannot leave out a binder around the test" $name))))
(= (gslt:cut $n $xs) ((gslt:take $n $xs) (gslt:after $n $xs)))
(= (gslt:after $n LNil) LNil)
(= (gslt:after $n (LCons $x $xs)) (if (> $n 0) (gslt:after (- $n 1) $xs) (LCons $x $xs)))
(= (gslt:tokens LNil) LNil)
(= (gslt:tokens (LCons $name $names)) (LCons (token $name) (gslt:tokens $names)))
(= (gslt:transform-variable (schema $rule) $side $scope $path $name)
   (let $token (token (gslt:transform-metavariable $name))
     (case (gslt:transform-spine $rule $side $path $name (gslt:length $scope))
       (((some LNil) $token)
        ((some $arguments)
         (form (LCons (token "@apply") (LCons $token
           (gslt:transform-arguments object $side $scope LNil 0 $arguments)))))
        (none (gslt:bad "undeclared binder dependency" $name))))))

; Frame extraction allows exactly a one-place transport. Other fields must
; be independent parameters. Inspecting them would be an additional guard.
(= (gslt:transform-hole $before $after $left $right)
   (if (and (== $left (fvar $before)) (== $right (fvar $after))) term
       (case ($left $right)
         ((((lambda $x (fvar $s)) (lambda $y (fvar $t)))
           (if (and (== $x $y) (and (== $s $before) (== $t $after))) binder none))
          ($other none)))))

(= (gslt:transform-slot $before $after $index $used $found LNil LNil) $found)
(= (gslt:transform-slot $before $after $index $used $found (LCons $x $xs) (LCons $y $ys))
   (case (gslt:transform-hole $before $after $x $y)
     ((none
       (case $x
         (((fvar $other)
           (if (and (== $x $y) (not (gslt:member $other $used)))
               (gslt:transform-slot $before $after (+ $index 1) (LCons $other $used) $found $xs $ys)
               none))
          ($blocked none))))
      ($hole
       (if (== $found none)
           (gslt:transform-slot $before $after (+ $index 1) $used (some ($index $hole)) $xs $ys)
           none)))))
(= (gslt:transform-slot $before $after $index $used $found LNil (LCons $y $ys)) none)
(= (gslt:transform-slot $before $after $index $used $found (LCons $x $xs) LNil) none)

(= (gslt:transform-frame $language $before $after $annotations (apply $head $xs) (apply $target $ys))
   (if (and (== $head $target) (not (== $before $after)))
       (let $label (repr $head)
         (case (gslt:transform-slot $before $after 0 (LCons $before (LCons $after LNil)) none $xs $ys)
           (((some ($port term)) (Frame (ContextPort $label $port none)))
            ((some ($port binder))
             (let* (((some $operator) (gslt:find-rule $head (gslt:language-term-index $language)))
                    ((some $parameter) (gslt:nth (gslt:occurrence-params $operator $xs) $port)))
               (case (gslt:parameter-type $parameter)
                 (((some (tarrow $domain $_)) (Frame (ContextPort $label $port (some $domain))))
                  ((some (tpi $_2 $domain $_3)) (Frame (ContextPort $label $port (some $domain))))
                  ($_4 none)))))
            (none none))))
       none))
; A vector consumes a prefix. Only independent parameters may precede
; the changed slot, and only the remainder may follow it. A bag or set
; selects one arbitrary member when the other members form the rest.
(= (gslt:collection-place vec $index $size)
   (if (== (+ $index 1) $size) (some $index) none))
(= (gslt:collection-place bag $index $size) (if (== $size 1) (some "each") none))
(= (gslt:collection-place set $index $size) (if (== $size 1) (some "each") none))
(= (gslt:transform-frame $language $before $after $annotations (coll $kind $xs (some $rest))
                                                               (coll $target $ys (some $tail)))
   (if (and (== $kind $target)
            (and (== $rest $tail)
                 (not (or (== $before $after) (or (== $before $rest) (== $after $rest))))))
       (let $used (LCons $before (LCons $after (LCons $rest LNil)))
         (case (gslt:transform-slot $before $after 0 $used none $xs $ys)
           (((some ($port term))
             (case ((gslt:lookup-type $annotations LNil) (gslt:collection-place $kind $port (gslt:length $xs)))
               ((((some $role) (some $place)) (Frame (ContextPort (gslt:role-head $kind $role) $place none)))
                ($other none))))
            ($other none)))) none))

; Two appearances of a literal can choose their carriers independently
; in a directional judgment. A repeated formal still has a single sort
; in the joint context. Equations and context frames remain homogeneous.
(= (gslt:step-formation $language $types $premises $bound $lhs $rhs)
   (gslt:rule-formation directional directional $language $types $premises $bound $lhs $rhs))

(= (gslt:transform-endpoint-sorts $scope $source $target)
   (if (== $source $target) (gslt:transform-type-in $scope $source)
       (gslt:format "(sorts {} {})"
       (gslt:transform-type-in $scope $source) (gslt:transform-type-in $scope $target))))

; A tuple is one ordered sequence of input and output positions. Each
; field sees its own captures and those received in the earlier fields.
(= (gslt:field-sort inferred $language $context $bound $arg)
   ((gslt:choose-formation (gslt:formation-candidates $language $context $bound $arg)) inferred))
(= (gslt:field-sort (LCons $sort $rest) $_ $_2 $_3 $_4) ($sort $rest))
(= (gslt:field-sort LNil $_ $_2 $_3 $_4) (empty))

(= (gslt:premise-scope $schema $names LNil) $names)
(= (gslt:premise-scope $schema $names (LCons $sort $more))
   (gslt:premise-scope $schema (LCons (gslt:scope-name $schema none $names) $names) $more))

(= (gslt:close-names LNil $body) $body)
(= (gslt:close-names (LCons $name $rest) $body) (gslt:close-names $rest (gslt:binder-form $name $body)))

(= (gslt:scope-goal LNil $names $body) $body)
(= (gslt:scope-goal (LCons $sort $sorts) $names $body)
   (let $binders (LCons $sort $sorts)
     (form (LCons (token "scope")
       (LCons (form (LCons (token "sorts") (gslt:transform-sort-list (gslt:reverse $binders))))
       (LCons (gslt:close-names (gslt:take (gslt:length $binders) $names) $body) LNil))))))

; A view is one pattern of the rule at its sort, below the binders of its
; frame. The binders of a frame stand in other patterns, so a premise
; waits until these have their views.
(= (gslt:formed-premises $language $context $mask $seen $views LNil LNil) $views)
(= (gslt:formed-premises $language $context $mask $seen $views (LCons $first $_) LNil)
   (gslt:bad "a premise stands below a binder of its own answer" $first))
(= (gslt:formed-premises $language $context $mask $seen $views $waiting (LCons (gslt:call $k $premise) $rest))
   (case (gslt:premise-views $language $context $mask $seen $views $k LNil $premise)
     ((waiting
       (gslt:formed-premises $language $context $mask $seen $views (LCons (gslt:call $k $premise) $waiting) $rest))
      ((gslt:bad $why $where) (gslt:bad $why $where))
      ($new
       (gslt:formed-premises $language $context $mask $seen (gslt:append $new $views) LNil
         (gslt:append (gslt:reverse $waiting) $rest))))))
(= (gslt:numbered-calls $k LNil) LNil)
(= (gslt:numbered-calls $k (LCons $call $calls)) (LCons (gslt:call $k $call) (gslt:numbered-calls (+ $k 1) $calls)))
(= (gslt:premise-views $language $context $mask $seen $views $k $scope $premise)
   (case $premise
     (((allof $collection $member $body)
       (case (gslt:lookup-type $context $collection)
         (((some (tcoll $_ $element))
           (let $at (place:around $mask $seen $scope (fvar $collection))
             (gslt:premise-views $language (LCons ($member $element) $context) $mask
               (place:entered $member $at $seen) $views $k $at $body)))
          ($_2 (gslt:bad "quantification needs a captured finite collection" $collection)))))
      ((step $s $t) (gslt:views-below $language $context $views $k (place:around $mask $seen $scope $s) $premise))
      ((path $s $t) (gslt:views-below $language $context $views $k (place:around $mask $seen $scope $s) $premise))
      ($_3 (gslt:views-below $language $context $views $k $scope $premise)))))
(= (gslt:views-below $language $context $views $k $scope $judgment)
   (case (gslt:slot-sorts $views $scope)
     ((waiting waiting)
      ((gslt:bad $why $where) (gslt:bad $why $where))
      ($bound (gslt:judgment-views $language $context $k $scope $bound $judgment)))))
(= (gslt:judgment-views $language $context $k $scope $bound $judgment)
   (case $judgment
     (((step $s $t) (gslt:transition-views $k $scope (gslt:step-formation $language $context LNil $bound $s $t)))
      ((path $s $t) (gslt:transition-views $k $scope (gslt:step-formation $language $context LNil $bound $s $t)))
      ((scoped $binders $type $s $t)
       (gslt:scoped-views $language $context $k $scope $bound $binders $type $type $s $t))
      ((scoped-path $binders $from $to $s $t)
       (gslt:scoped-views $language $context $k $scope $bound $binders $from $to $s $t))
      ((query $relation $args)
       (let $fields (gslt:call-sorts $language $relation $args)
         (if (if (== $fields inferred) (gslt:any-unsorted $language $context $bound $args) False)
             (gslt:bad "an abstraction as an argument of an undeclared relation needs a sort" $relation)
             (gslt:argument-views $language $context $k $scope $bound 0 $fields $args))))
      ($_ LNil))))
(= (gslt:transition-views $k $scope (Formation $source $target $_ $left $right))
   (LCons ((place:end $k from) (gslt:view $source $scope $left))
   (LCons ((place:end $k to) (gslt:view $target $scope $right)) LNil)))
(= (gslt:scoped-views $language $context $k $scope $bound $binders $from $to $s $t)
   (let* (($inside (gslt:append $binders $bound))
          ($frame (gslt:append (place:own-slots $k $binders) $scope))
          ($left (gslt:carrier-annotations $language $context $inside LNil $from $s))
          ($right (gslt:carrier-annotations $language $context $inside LNil $to $t)))
     (LCons ((place:own $k) (gslt:view none $scope (LCons (LNil (FreeSort none $inside)) LNil)))
     (LCons ((place:end $k from) (gslt:view $from $frame $left))
     (LCons ((place:end $k to) (gslt:view $to $frame $right)) LNil)))))
; Nothing chooses among several sorts for the binder of such an argument.
(= (gslt:any-unsorted $language $context $bound LNil) False)
(= (gslt:any-unsorted $language $context $bound (LCons $arg $args))
   (if (if (gslt:is-abstraction $arg)
           (> (gslt:length (gslt:dedup (gslt:formation-candidates $language $context $bound $arg))) 1)
           False)
       True (gslt:any-unsorted $language $context $bound $args)))
; A declared field supplies its expected sort before a literal is read.
(= (gslt:argument-views $language $context $k $scope $bound $i $fields LNil)
   (if (or (== $fields inferred) (== $fields LNil)) LNil (empty)))
(= (gslt:argument-views $language $context $k $scope $bound $i $fields (LCons $arg $rest))
   (let* ((($type $more) (gslt:field-sort $fields $language $context $bound $arg))
          ($here (gslt:carrier-annotations $language $context $bound LNil $type $arg)))
     (LCons ((place:argument $k $i) (gslt:view $type $scope $here))
       (gslt:argument-views $language $context $k $scope $bound (+ $i 1) $more $rest))))

; The sorts of some binders, nearest first. A sort can mention binders
; that stand further out, and these have to be among them.
(= (gslt:slot-sorts $views LNil) LNil)
(= (gslt:slot-sorts $views (LCons $slot $outer))
   (case (gslt:slot-sort $views $slot $outer)
     ((waiting waiting)
      ((gslt:bad $why $where) (gslt:bad $why $where))
      ($sort
       (case (gslt:slot-sorts $views $outer)
         ((waiting waiting)
          ((gslt:bad $why $where) (gslt:bad $why $where))
          ($sorts (LCons $sort $sorts))))))))
(= (gslt:slot-sort $views (place:slot $label (place:origin $key $path $i)) $outer)
   (case (gslt:lookup-type $views $key)
     ((none waiting)
      ((some (gslt:view $_ $frame $annotations))
       (let* (((some (FreeSort $_2 $bound)) (gslt:lookup-type $annotations $path))
              ((some $sort) (gslt:nth $bound $i)))
         (if (== (gslt:lift-type 0 1 $sort) $sort) $sort
             (gslt:sort-below $sort $outer
               (gslt:append (place:slots-after $key $path (+ $i 1) (- (gslt:length $bound) (gslt:length $frame)))
                            $frame))))))))
(= (place:slots-after $key $path $i $n)
   (if (< $i $n) (LCons (place:slot none (place:origin $key $path $i)) (place:slots-after $key $path (+ $i 1) $n)) LNil))
(= (gslt:sort-below $sort $outer $mentioned)
   (let $type (gslt:instantiate-type $sort (gslt:binder-indices $outer $mentioned))
     (case (gslt:bad-in $type) (((some $bad) $bad) (none $type)))))
(= (gslt:binder-indices $outer LNil) LNil)
(= (gslt:binder-indices $outer (LCons (place:slot $_ $origin) $rest))
   (LCons (case (gslt:origin-index $origin $outer 0)
            (((some $i) (bvar $i)) (none (gslt:bad "undeclared binder dependency" $origin))))
     (gslt:binder-indices $outer $rest)))
(= (gslt:origin-index $origin LNil $i) none)
(= (gslt:origin-index $origin (LCons (place:slot $_ $here) $slots) $i)
   (if (== $origin $here) (some $i) (gslt:origin-index $origin $slots (+ $i 1))))

; The names that have a value where the premises run, each with the
; binders on which it depends. An unsupplied collection remainder
; has no value unless there is a request for its domain.
(= (gslt:valued-names $kind $calls $lhs $rhs)
   (let* (($supplied (gslt:append (gslt:names $lhs) (gslt:append (if (== $kind equation) (gslt:names $rhs) LNil)
                                                      (gslt:untested-names $calls))))
          ($rests (gslt:undeclared (gslt:rest-names $rhs) $supplied)))
     (gslt:dedup (gslt:append $supplied
       (gslt:append (gslt:offered-names $calls) (gslt:undeclared (gslt:names $rhs) $rests))))))
; A sort parameter is fixed outside the object binders of the rule.
; Recover its type from the structural sort operator of the elaborated
; signature. Its printed category can be renamed by the declaration.
(= (gslt:parameter-kind $terms)
   (if (gslt:has-indexed $terms)
       (case (gslt:rule-of Arrow $terms)
         (((some (grule Arrow $universe $_ $_2 $_3)) (some (tbase $universe)))
          ($_4 none)))
       none))

(= (gslt:telescopes $kind $context $mask $seen $views LNil) LNil)
(= (gslt:telescopes $kind $context $mask $seen $views (LCons $name $names))
   (let $rest (gslt:telescopes $kind $context $mask $seen $views $names)
     (case (gslt:lookup-type $context $name)
       (((some $type)
         (let $slots (if (== $kind (some $type)) LNil (gslt:get-or (place:decisive $mask $name $seen) LNil))
           (LCons (binding $name (place:labels $slots) (gslt:slot-sorts $views $slots) $type) $rest)))
        (none $rest)))))
(= (gslt:some-bindings $names LNil) LNil)
(= (gslt:some-bindings $names (LCons (binding $x $labels $sorts $type) $rest))
   (let $more (gslt:some-bindings $names $rest)
     (if (gslt:member $x $names) (LCons (binding $x $labels $sorts $type) $more) $more)))
; The names of a side that the match or a call does not supply.
(= (gslt:result-names $calls $rhs $bound)
   (gslt:undeclared (gslt:append (gslt:offered-names $calls)
                      (gslt:undeclared (gslt:names $rhs) (gslt:premises-typed-variables $calls)))
                    (gslt:append (gslt:rest-names $rhs) $bound)))

; All places of a variable have to name the binders on which it depends
; once an exclusion took some away.
(= (gslt:places-agree $mask $bindings LNil) none)
(= (gslt:places-agree $mask $bindings (LCons (place:at $x $slots $_) $places))
   (if (if (place:constrained $x $mask)
           (case (gslt:find-binding $x $bindings)
             (((some (binding $_2 $deps $sorts $type)) (== (gslt:arguments-at $mask $x $deps (place:labels $slots)) none))
              (none False)))
           False)
       (some $x) (gslt:places-agree $mask $bindings $places)))

; The rule with the sorts of its patterns and the binders of its names.
(= (gslt:read-rule $kind $language (rewrite $name $context $calls $lhs $rhs $binding) $mask $seen $written
     (Formation $source $target $_ $left $right))
   (let $views (gslt:formed-premises $language $context $mask $seen
                 (LCons ((place:side left) (gslt:view $source LNil $left))
                 (LCons ((place:side right) (gslt:view $target LNil $right)) LNil))
                 LNil (gslt:numbered-calls 0 $calls))
     (case $views
       (((gslt:bad $why $where) (gslt:bad $why $where))
        ($_2
         (let* (($active (place:active $mask $seen $mask))
                ($sorts (gslt:parameter-kind (gslt:language-term-index $language)))
                ($bindings (gslt:telescopes $sorts $context $mask $seen $views (gslt:valued-names $kind $calls $lhs $rhs)))
                ($origin (input:prepared $binding $written $calls))
                ($schema (schema (rewrite $name $context $calls $lhs $rhs (inputs $origin $bindings)))))
           (case ((gslt:bad-in ($bindings $origin)) (gslt:places-agree $active $bindings $seen))
             (((none none)
               (gslt:read $schema (gslt:judging $language $context $active $bindings $views (gslt:append (gslt:names $lhs) (gslt:names $rhs)) $calls)))
              (((some $bad) $_3) $bad)
              (($_4 (some $x)) (gslt:bad "a binder argument disagrees with a local freshness condition" $x))))))))))
(= (gslt:formed-spec $mask $context $occurrences $bindings none)
   (case (gslt:site-occurrences $mask $bindings $occurrences)
     (((some $sites) (some (spec (gslt:dependencies-of $context $bindings) $sites))) (none none))))
(= (gslt:formed-spec $mask $context $occurrences $bindings (spec $deps $sites))
   (some (spec $deps (input:endpoints $sites))))
; A written declaration has to keep to the exclusions as well.
(= (gslt:keeps-exclusions $mask LNil $bindings $sites) True)
(= (gslt:keeps-exclusions $mask (LCons (site $x $side $path $names) $rest) $bindings $sites)
   (if (if (place:constrained $x $mask)
           (let (some (binding $_ $deps $sorts $type)) (gslt:find-binding $x $bindings)
             (case (gslt:arguments-at $mask $x $deps $names)
               (((some $args) (== (gslt:occurrences-at $x $side $path $sites) (LCons $args LNil))) (none False))))
           True)
       (gslt:keeps-exclusions $mask $rest $bindings $sites) False))
(= (gslt:rule-error $mask $occurrences $bindings $kind $lhs $rhs $left $right (spec $deps $sites))
   (if (gslt:keeps-exclusions $mask $occurrences $bindings $sites)
       (gslt:check-binding-sites $kind $lhs $rhs $left $right $deps $sites)
       (gslt:bad "a binder argument disagrees with a local freshness condition" $kind)))

(= (gslt:form-rewrite $language (rewrite $name $types $premises $lhs $rhs $binding) (gslt:plan $calls $mask $seen $written)
     (Formation $source $target $context $left $right))
   (case (gslt:read-rule rewrite $language (rewrite $name $context $calls $lhs $rhs $binding) $mask $seen $written
           (Formation $source $target $context $left $right))
     (((gslt:read $schema $env)
       (let* (((gslt:judging $_2 $_3 $active $bindings $views $sides $_4) $env)
              ($occurrences (gslt:append (gslt:sites left LNil LNil $lhs) (gslt:sites right LNil LNil $rhs)))
              ($bound (gslt:names $lhs))
              ($initial (gslt:some-bindings (gslt:append $bound (gslt:result-names $calls $rhs $bound)) $bindings)))
         (case (gslt:formed-spec $active $context $occurrences $bindings $binding)
           (((some $spec)
             (case (gslt:rule-error $active $occurrences $bindings rewrite $lhs $rhs $left $right $spec)
               ((none
                 (let $declared (rewrite $name $context $calls $lhs $rhs $spec)
                   (gslt:render-rewrite $declared $source $target $left $right
                     (gslt:complete-domains $language rewrite $initial $calls $declared
                       (gslt:transform-premises $env $schema 0 $calls))
                     right)))
                ($bad $bad))))
            (none (gslt:bad "a rewrite needs a declared capture at every occurrence" $name))))))
      ($bad $bad))))

(= (gslt:form-equation-at $language (equation $name $types $premises $lhs $rhs $binding) $plan (gslt:bad $why $where))
   (gslt:bad $why $where))
(= (gslt:form-equation-at $language (equation $name $types $premises $lhs $rhs $binding) (gslt:plan $calls $mask $seen $written)
     (Formation $type $same $context $left $right))
   (case (gslt:read-rule equation $language (rewrite $name $context $calls $lhs $rhs $binding) $mask $seen $written
           (Formation $type $same $context $left $right))
     (((gslt:read $schema $env)
       (let* (((gslt:judging $_2 $_3 $active $bindings $views $sides $_4) $env)
              ($occurrences (gslt:append (gslt:sites left LNil LNil $lhs) (gslt:sites right LNil LNil $rhs)))
              ($initial (gslt:some-bindings (gslt:append $sides (gslt:result-names $calls $rhs $sides)) $bindings))
              ((some $spec) (gslt:formed-spec $active $context $occurrences $bindings $binding)))
         (case (gslt:rule-error $active $occurrences $bindings equation $lhs $rhs $left $right $spec)
           ((none
             (let* (($declared (rewrite $name $context $calls $lhs $rhs $spec))
                    ($from (gslt:transform-pattern (formed (schema $declared) $left) left LNil LNil $lhs))
                    ($to (gslt:transform-pattern (formed (schema $declared) $right) right LNil LNil $rhs))
                    ($goals (gslt:transform-premises $env $schema 0 $calls)))
               (case (gslt:bad-in ($from $to $goals))
                 ((none (EquationInstance $type (Views $left $right) $from $to
                          (gslt:complete-domains $language equation $initial $calls $declared $goals) $declared))
                  ((some $bad) $bad)))))
            ($bad $bad)))))
      ($bad $bad))))

; Print the calls. (gslt:below SORTS NAMES LABELS) are the binders around
; a judgment: their sorts, the names that they get in the text, and their
; labels in the rule.
(= (gslt:transform-premises $env $schema $k LNil) LNil)
(= (gslt:transform-premises $env $schema $k (LCons $call $calls))
   (let* (($p (gslt:transform-premise $env $schema $k (gslt:below LNil LNil LNil) $call))
          ($rest (gslt:transform-premises $env $schema (+ $k 1) $calls)))
     (case $p
       (((form (LCons (token "form-input") (LCons $_ (LCons (token $x) LNil))))
         (gslt:check-input-after-steps $x $p $rest))
        ($other (LCons $other $rest))))))

; A step may constrain only the outer constructor of an operand.
; Let consecutive steps on the same input determine its missing fields
; before checking its sort. Keep every check and the authored step order.
(= (gslt:check-input-after-steps $x $check LNil) (LCons $check LNil))
(= (gslt:check-input-after-steps $x $check (LCons $next $rest))
   (let $uses (case $next
                (((form (LCons (token "step") (LCons $_ (LCons $from $_1))))
                  (gslt:member $x (gslt:step-tokens $from LNil)))
                 ($other False)))
     (if $uses (LCons $next (gslt:check-input-after-steps $x $check $rest))
               (LCons $check (LCons $next $rest)))))
(= (gslt:transform-premise $env $schema $k $below $premise)
   (case $premise
     (((step $s $t) (gslt:render-transition $env $schema "step" $k $below LNil $s $t))
      ((path $s $t) (gslt:render-transition $env $schema "path" $k $below LNil $s $t))
      ((scoped $binders $_ $s $t) (gslt:render-transition $env $schema "step" $k $below $binders $s $t))
      ((scoped-path $binders $_ $_2 $s $t) (gslt:render-transition $env $schema "path" $k $below $binders $s $t))
      ((query $relation $args) (gslt:render-relation $env $schema $k $below $relation $args))
      ((fresh $name $subject) (gslt:nominal-test $env $schema $k $below $name $subject))
      ((allof $collection $member $body) (gslt:render-each $env $schema $k $below $collection $member $body))
      ((gslt:inhabits $name)
       (let* (((gslt:judging $_ $context $_2 $bindings $_3 $_4 $calls) $env)
              ($offer (gslt:inhabited-goal $context $schema $bindings $name))
              ($inputs (gslt:collect-fields gslt:call-source (gslt:take $k $calls))))
         (if (gslt:member $name $inputs)
             (case $offer
               (((form (LCons (token "inhabited") $fields))
                 (form (LCons (token "form-input") $fields)))
                ($other $other)))
             $offer)))
      ($other (gslt:bad "a premise needs a scoped judgment" $other)))))

; A pattern or a single name below these binders. A variable is applied
; to the ones on which it depends.
(= (gslt:render-operand $schema $mask $labels $view $names $p $site)
   (gslt:transform-pattern (formed $schema $view) (gslt:operand (gslt:sites $site LNil LNil $p) $mask $labels) $names LNil $p))
(= (gslt:render-name $schema $mask $labels $names $x)
   (gslt:transform-variable $schema (gslt:operand (LCons (site $x support LNil LNil) LNil) $mask $labels) $names LNil $x))

; A step on a variable opens the binders on which the variable depends,
; unless the premise stands in a scope already.
(= (gslt:opened-by $bindings $bound $binders $s)
   (if (== $binders LNil)
       (case (place:body $bound $s)
         (((some $x)
           (case (gslt:find-binding $x $bindings)
             (((some (binding $_ $labels $sorts $_2)) (gslt:opening $sorts $labels)) (none (gslt:opening LNil LNil)))))
          (none (gslt:opening LNil LNil))))
       (gslt:opening $binders (gslt:replicate (gslt:length $binders) none LNil))))
(= (gslt:render-transition $env $schema $head $k (gslt:below $bound $names $labels) $binders $s $t)
   (let* (((gslt:judging $_ $_2 $mask $bindings $views $_3 $_4) $env)
          ((gslt:opening $sorts $own) (gslt:opened-by $bindings $bound $binders $s))
          ($scope (gslt:premise-scope $schema $names $sorts))
          ($around (gslt:append $own $labels))
          ((some (gslt:view $source $_5 $left)) (gslt:lookup-type $views (place:end $k from)))
          ((some (gslt:view $target $_6 $right)) (gslt:lookup-type $views (place:end $k to))))
     (gslt:scope-goal $sorts $scope
       (form (LCons (token $head) (LCons (token (gslt:transform-endpoint-sorts $scope $source $target))
         (LCons (gslt:render-operand $schema $mask $around $left $scope $s (input-site $k 0))
         (LCons (gslt:render-operand $schema $mask $around $right $scope $t (input-site $k 1)) LNil))))))))
(= (gslt:render-relation $env $schema $k $below $relation $args)
   (let (Arguments $sorts $values) (gslt:relation-operands $env $schema $k $below 0 $args)
     (form (LCons (token "relation") (LCons (token (repr $relation))
       (LCons (form (LCons (token "sorts") $sorts)) $values))))))
(= (gslt:relation-operands $env $schema $k $below $i LNil) (Arguments LNil LNil))
(= (gslt:relation-operands $env $schema $k (gslt:below $bound $names $labels) $i (LCons $arg $rest))
   (let* (((gslt:judging $_ $_2 $mask $_3 $views $_4 $_5) $env)
          ((some (gslt:view $type $_6 $view)) (gslt:lookup-type $views (place:argument $k $i)))
          ((Arguments $sorts $values)
           (gslt:relation-operands $env $schema $k (gslt:below $bound $names $labels) (+ $i 1) $rest)))
     (Arguments (LCons (token (gslt:transform-type-in $names $type)) $sorts)
                (LCons (gslt:render-operand $schema $mask $labels $view $names $arg (input-site $k $i)) $values))))

; A name that only one member test uses has a value for each member. The
; names of a test inside a test belong to the inner one.
(= (gslt:private-names $env $k $member $body)
   (case $body
     (((allof $_ $_2 $_3) LNil)
      ((gslt:inhabits $name) (LCons $name LNil))
      ($_4
       (let (gslt:judging $_5 $context $_7 $_8 $_9 $shared $calls) $env
         (gslt:undeclared (gslt:drop-name $member (gslt:dedup (gslt:test-parameters $context $body)))
           (gslt:append $shared (gslt:append (gslt:offered-names $calls)
                                  (gslt:names-of-premises (gslt:calls-but $k $calls))))))))))
; The name of a freshness test is a parameter if it has a sort.
(= (gslt:test-parameters $context $body)
   (case $body
     (((fresh $name $subject)
       (if (== (gslt:lookup-type $context $name) none) (gslt:names $subject) (LCons $name (gslt:names $subject))))
      ($_ (gslt:premise-typed-variables $body)))))
; A private field of a guard gets its value at the member, without
; any dependency on a captured field of the enclosing rule. Only
; the name tested for absence must also be apart from the binders.
(= (gslt:guard-fields $body LNil) LNil)
(= (gslt:guard-fields $body (LCons ($name $own) $values))
   (LCons ($name (case $body (((fresh $_1 $_) (gslt:local-field $own)) ($_2 $own)))) (gslt:guard-fields $body $values)))
(= (gslt:asked-inside $context $bindings $scope $values $body $goal)
   (case $body
     (((fresh $name $_)
       (let* (($depth (gslt:length $scope)) ($fields (gslt:some-values $context $bindings $depth $values))
              ($tail (case (gslt:lookup-type $values $name)
                 (((some (gslt:local-field $own))
                   (let (some $type) (gslt:member-value-type $context $bindings $depth $name)
                     (gslt:kept-apart (gslt:type-tree LNil $type) $own $scope (LCons $goal LNil))))
                  ($_2 (LCons $goal LNil))))))
         (if (== $fields LNil) $goal
             (form (LCons (token "when") (gslt:append $fields $tail))))))
      ((query $relation $_4)
       (if (or (== $values LNil) (not (condition:is-test $relation))) $goal
           (form (LCons (token "when")
                   (gslt:append (gslt:some-values $context $bindings (gslt:length $scope) $values) (LCons $goal LNil))))))
      ($_3 $goal))))
(= (gslt:some-values $context $bindings $depth LNil) LNil)
(= (gslt:some-values $context $bindings $depth (LCons ($name $slot) $values))
   (let* (((some $type) (gslt:member-value-type $context $bindings $depth $name))
          ($own (case $slot (((gslt:local-field $x) $x) ($normal $normal)))))
     (LCons (form (LCons (token "inhabited") (LCons (gslt:type-tree LNil $type) (LCons (token $own) LNil))))
       (gslt:some-values $context $bindings $depth $values))))
; A member witness is chosen inside the collection's own scope. The
; additional binders of its uses are the arguments of that witness.
(= (gslt:member-value-type $context $bindings $depth $name)
   (case (gslt:find-binding $name $bindings)
     (((some (binding $_ $_2 $sorts $type))
       (some (gslt:spine-type (gslt:take (- (gslt:length $sorts) $depth) $sorts) $type)))
      (none (gslt:lookup-type $context $name)))))
(= (gslt:kept-apart $sort $own LNil $goals) $goals)
(= (gslt:kept-apart $sort $own (LCons $name $names) $goals)
   (LCons (form (LCons (token "fresh") (LCons $sort (LCons (token $name) (LCons (token $own) LNil)))))
     (gslt:kept-apart $sort $own $names $goals)))
(= (gslt:calls-but $k LNil) LNil)
(= (gslt:calls-but $k (LCons $call $calls)) (if (== $k 0) $calls (LCons $call (gslt:calls-but (- $k 1) $calls))))
; A nested collection is reopened at the selected binder positions of
; the outer test. Equal depths alone do not imply matching sorts.
(= (gslt:member-ports $bound $sorts $indices)
   (case ($sorts $indices)
     (((LNil (some LNil)) True)
      (((LCons $sort $more) (some (LCons (bvar $i) $rest)))
       (and (== (gslt:nth $bound $i) (some $sort)) (gslt:member-ports $bound $more (some $rest))))
      ($_ False))))
(= (gslt:render-each $env $schema $k (gslt:below $bound $names $labels) $collection $member $body)
   (let (gslt:judging $language $context $mask $bindings $views $shared $calls) $env
     (case (gslt:find-binding $collection $bindings)
       (((some (binding $_ $own $sorts (tcoll $kind $element)))
         (let* (($new (if (== $bound LNil) $sorts LNil))
                ($scope (gslt:premise-scope $schema $names $new))
                ($inside (if (== $bound LNil) (gslt:below $sorts $scope $own) (gslt:below $bound $names $labels)))
                ((gslt:below $around $_2 $visible) $inside)
                ($each (gslt:scope-name $schema (some $member) $scope))
                ($own-values (gslt:guard-fields $body
                               (gslt:private-tokens (gslt:member-tests (gslt:take $k $calls)) $each 0
                                 (gslt:private-names $env $k $member $body))))
                ($local (lexical $member $each (gslt:length $around) $own-values $schema))
                ($tested (gslt:judging $language (LCons ($member $element) $context) $mask
                           (LCons (binding $member LNil LNil $element) $bindings) $views (LCons $member $shared) $calls))
                ($test (gslt:transform-premise $tested $local $k $inside $body))
                ($goal (gslt:asked-inside $context $bindings $scope $own-values $body $test)))
           (if (gslt:member-ports $around $sorts (gslt:arguments-at $mask $collection $own $visible))
               (gslt:scope-goal $new $scope
                 (form (LCons (token "each") (LCons (token (gslt:transform-type (tcoll $kind $element)))
                   (LCons (gslt:render-name $schema $mask $visible $scope $collection)
                   (LCons (gslt:binder-form $each $goal) LNil))))))
               (gslt:bad "a collection test needs matching binder sorts" $collection))))
        ($_3 (gslt:bad "quantification needs a captured finite collection" $collection))))))

; Testing support does not force an open argument to be constant. Each
; variable of the subject is opened at new names for those of its
; binders that do not stand around the place already.
(= (gslt:missing-binders $bindings $mask $labels LNil $found) $found)
(= (gslt:missing-binders $bindings $mask $labels (LCons (site $x $_ $_2 $own) $sites) (gslt:opening $sorts $extra))
   (gslt:missing-binders $bindings $mask $labels $sites
     (case (gslt:find-binding $x $bindings)
       (((some (binding $_3 $deps $domains $_4))
         (let $around (gslt:append $own (gslt:append $extra $labels))
           (if (== (gslt:arguments-at $mask $x $deps $around) none)
               (let (gslt:added $new $names $_5) (gslt:absent-binders $around $deps $domains)
                 (gslt:opening (gslt:append $sorts $new) (gslt:append $extra $names)))
               (gslt:opening $sorts $extra))))
        (none (gslt:opening $sorts $extra))))))
; Traverse the telescope from outside in. Reused names may be among
; other surrounding binders. Apply the induced substitution to each
; domain, then lift that substitution under each newly opened binder.
(= (gslt:absent-binders $around LNil LNil) (gslt:added LNil LNil LNil))
(= (gslt:absent-binders $around (LCons $label $labels) (LCons $sort $sorts))
   (let* (((gslt:added $new $extra $positions) (gslt:absent-binders $around $labels $sorts))
          ($known (if (== $label none) none (gslt:index-of $label $around 0))))
     (case $known
       (((some $i)
         (gslt:added $new $extra (LCons (bvar (+ $i (gslt:length $extra))) $positions)))
        (none
         (gslt:added (LCons (gslt:instantiate-type $sort $positions) $new)
                     (LCons $label $extra)
                     (LCons (bvar 0) (gslt:edit-patterns (ShiftIndices 1) 0 $positions))))))))

(= (gslt:nominal-test $env $schema $k (gslt:below $bound $names $labels) $name $subject)
   (let* (((gslt:judging $_ $_1 $mask $bindings $_2 $_3 $_4) $env)
          ((gslt:opening $new $extra)
           (gslt:missing-binders $bindings $mask $labels (gslt:sites support LNil LNil $subject) (gslt:opening LNil LNil)))
          ($scope (gslt:premise-scope $schema $names $new))
          ($inside (gslt:below (gslt:append $new $bound) $scope (gslt:append $extra $labels))))
     (gslt:scope-goal $new $scope (gslt:render-test $env $schema $k $inside $name $subject))))
(= (gslt:render-test $env $schema $k (gslt:below $bound $names $labels) $name $subject)
   (let* (((gslt:judging $language $context $mask $bindings $_ $_2 $_3) $env)
          ($type (gslt:choose-formation (gslt:formation-candidates $language $context $bound $subject)))
          ($view (gslt:carrier-annotations $language $context $bound LNil $type $subject)))
     (form (LCons (token "fresh") (LCons (token (gslt:transform-type-in $names $type))
       (LCons (gslt:tested-name $context $schema $mask $labels $names $name)
       (LCons (gslt:render-operand $schema $mask $labels $view $names $subject (input-site $k 0)) LNil)))))))
(= (gslt:tested-name $context $schema $mask $labels $scope $name)
   (case $name
     (((lit-symbol (place:level $level $_)) (token (gslt:get-or (gslt:nth $scope (place:level-index $level $scope)) "")))
      ($_2
       (if (== (gslt:lookup-type $context $name) none)
           (form (LCons (token "literal-name") (LCons (token (repr $name)) LNil)))
           (gslt:render-name $schema $mask $labels $scope $name))))))

; The left side of a rewrite and its calls supply values, and so does
; either side of an equation. A further parameter still needs one.
(= (gslt:supplied-names $kind $calls $lhs $rhs)
   (gslt:append (gslt:names $lhs)
     (gslt:append (if (== $kind equation) (gslt:names $rhs) LNil)
       (gslt:append (gslt:premises-typed-variables $calls) (gslt:names-of-premises $calls)))))
(= (gslt:missing-domains $kind $context $ps $lhs $rhs)
   (gslt:unsupplied-names $kind $context (gslt:rule-calls $kind $context $ps $lhs $rhs) $lhs $rhs))
(= (gslt:unsupplied-names $kind $context $calls $lhs $rhs)
   (gslt:undeclared (gslt:dedup (gslt:append (gslt:context-names $context)
                                  (if (== $kind equation) LNil (gslt:names $rhs))))
                    (gslt:supplied-names $kind $calls $lhs $rhs)))

; A parameter that no match and no call supplies stands for every value
; of its sort, and its premise offers the values. It may depend on the
; binders around its occurrences in the result that no exclusion names.
; The rest of a collection needs its members from the left or a call.
; A value that no later call reads is not a parameter of the calls.
(= (gslt:offered-names LNil) LNil)
(= (gslt:offered-names (LCons $call $calls))
   (let $names (gslt:offered-names $calls)
     (case $call
       (((gslt:inhabits $name) (if (gslt:member $name (gslt:names-of-premises $calls)) (LCons $name $names) $names))
        ($_ $names)))))

(= (gslt:inhabited-goal $context $schema $bindings $name)
   (case (gslt:value-type $context $bindings $name)
     (((some $type)
       (form (LCons (token "inhabited") (LCons (gslt:type-tree LNil $type)
         (LCons (token (gslt:variable-token $schema $name)) LNil)))))
      (none (gslt:bad "a premise tests a variable that has no value" $name)))))
(= (gslt:value-type $context $bindings $name)
   (case (gslt:find-binding $name $bindings)
     (((some (binding $name $names $sorts $type)) (some (gslt:spine-type $sorts $type)))
      (none (gslt:lookup-type $context $name)))))

; A parameter that no part of the rule names needs some value. Reuse
; an actual root capture or a declared constant when possible. The
; remaining domains are inhabited in the caller's scope.
(= (gslt:captured-sort $type LNil) False)
(= (gslt:captured-sort $type (LCons (binding $n $ns $sorts $ty) $rest))
   (if (and (== $sorts LNil) (== $type $ty)) True (gslt:captured-sort $type $rest)))

(= (gslt:constant-sort $type LNil) False)
(= (gslt:constant-sort $type (LCons (grule $label $category $params $laws $repr) $rest))
   (if (and (== $params LNil) (and (== $type (tbase $category))
            (case $laws (((indexed $_ $_2 $_3) False) ($_4 True)))))
       True (gslt:constant-sort $type $rest)))

(= (gslt:residual-domains $language $rule $bindings LNil) LNil)
(= (gslt:residual-domains $language $rule $bindings (LCons $name $names))
   (let* (((rewrite $label $context $premises $lhs $rhs $scope) $rule)
          ($tail (gslt:residual-domains $language $rule $bindings $names)))
     (case ((gslt:lookup-type $context $name) (gslt:find-binding $name $bindings))
       ((((some $_) (some $_2))
         (LCons (gslt:inhabited-goal $context (schema $rule) $bindings $name) $tail))
        (((some $type) none)
         (if (or (gslt:captured-sort $type $bindings)
                 (gslt:constant-sort $type (gslt:language-terms $language)))
             $tail
             (LCons (form (LCons (token "inhabited") (LCons (gslt:type-tree LNil $type) LNil))) $tail)))
        ($_3 $tail)))))

(= (gslt:complete-domains $language $kind $bindings $calls $rule $goals)
   (let* (((rewrite $label $context $premises $lhs $rhs $scope) $rule)
          ($missing (gslt:unsupplied-names $kind $context $calls $lhs $rhs)))
     (if (== $missing LNil) $goals
         (gslt:append $goals (gslt:residual-domains $language $rule $bindings $missing)))))

; Each formation of one source rule chooses its own two endpoints.
; An in-place step can be read as a context only when it keeps the
; enclosing operation, the other fields and the sort of the hole. Sides
; of another form have no enclosing operation.
(= (gslt:reading-frame $language $binding $premises $lhs $rhs (Formation $from $to $context $left $right))
   (case ($binding $premises)
     (((none (LCons (step (fvar $before) (fvar $after)) LNil))
       (if (and (== $from $to)
                (and (== (gslt:lookup-type $left LNil) (gslt:lookup-type $right LNil))
                     (== (gslt:lookup-type $context $before) (gslt:lookup-type $context $after))))
           (case ($lhs $rhs)
             ((((apply $_ $_2) (apply $_3 $_4)) (gslt:transform-frame $language $before $after $left $lhs $rhs))
              (((coll $_ $_2 (some $_3)) (coll $_4 $_5 (some $_6)))
               (gslt:transform-frame $language $before $after $left $lhs $rhs))
              ($_7 none)))
           none))
      ($other none))))

; A declaration may introduce a context. Interpreting it in another
; language asks for the conditional judgment at the same formation.
(= (gslt:rewrite-reading $role $language (rewrite $name $types $premises $lhs $rhs $binding))
   (gslt:rewrite-in $role (literal:at $language (rewrite $name)) $name $types $premises $lhs $rhs $binding))
(= (gslt:rewrite-in $role $language $name $types $premises $lhs $rhs $binding)
   (case (gslt:reading-plan rewrite $language $types $lhs $rhs $premises)
     (((gslt:plan $calls $mask $seen $read)
       (case (literal:formation (rewrite $name) rewrite $language $types $read $lhs $rhs)
         (((gslt:bad $reason $detail) (gslt:bad $reason $detail))
          ($form
           (case (if (== $role declaration)
                     (gslt:reading-frame $language $binding $premises $lhs $rhs $form) none)
             (((Frame $place) (Frame $place))
              ($other (gslt:form-rewrite $language (rewrite $name $types $premises $lhs $rhs $binding)
                                         (gslt:plan $calls $mask $seen $read) $form))))))))
      ($bad $bad))))

(= (gslt:render-rewrite (rewrite $name $context $premises $lhs $rhs $binding) $source $target $left $right $goals $output)
   (let* (($schema (schema (rewrite $name $context $premises $lhs $rhs $binding)))
          ($from (gslt:transform-pattern (formed $schema $left) left LNil LNil $lhs))
          ($to (gslt:transform-pattern (formed $schema $right) $output LNil LNil $rhs)))
     (case (gslt:bad-in ($from $to $goals))
       ((none (Instance (gslt:transform-endpoint-sorts LNil $source $target) $from $to $goals
                (rewrite $name $context $premises $lhs $rhs $binding)))
        ((some $bad) $bad)))))

(= (gslt:grouped-root $term)
   (case $term
     (((mlambda $_ $_2 $_3) True)
      ((lambda $_4 $body) (gslt:grouped-root $body))
      ($_5 False))))

(= (gslt:missing-formation (rewrite $name $types $premises $lhs $rhs $binding))
   (case (gslt:bad-in ((gslt:edit-pattern (CheckRule $types) 0 $lhs)
                       (gslt:edit-pattern (CheckRule $types) 0 $rhs)))
     (((some (gslt:bad $why $where)) (gslt:bad $why ($name $where)))
      (none (gslt:bad
        (if (or (gslt:grouped-root $lhs) (gslt:grouped-root $rhs))
            "no grouped formation was found with a homogeneous domain and a result independent of the block"
            "the sorts in this rewrite do not fit, or a name in it has none") $name)))))

(= (gslt:split-readings LNil) (Readings LNil LNil))
(= (gslt:split-readings (LCons $item $rest))
   (let (Readings $frames $rules) (gslt:split-readings $rest)
     (case $item
       (((Frame $place) (Readings (LCons $place $frames) $rules))
        ($other (Readings $frames (LCons $item $rules)))))))

(= (gslt:rewrite-readings $language $rule)
   (gslt:split-readings (gslt:dedup (gslt:tuple-list (collapse (gslt:rewrite-reading declaration $language $rule))))))

(= (gslt:context-readings $language $rule)
   (case $rule
     (((rewrite $name $types (LCons (step (fvar $before) (fvar $after)) LNil) $lhs $rhs none)
       (gslt:rewrite-readings $language $rule))
      ($other (Readings LNil LNil)))))
(= (gslt:frame-places $language $rule)
   (let (Readings $places $instances) (gslt:context-readings $language $rule) $places))

(= (gslt:transform-unit $terms $category none) (Unit none))
(= (gslt:transform-unit $terms $category (some $label))
   (case (gslt:rule-of $label $terms)
     (((some (grule $label $category LNil $algebra $representation))
       (Unit (some $label)))
      ($other (gslt:invalid "the carrier unit has a different result sort" $label)))))

; Declare the constructor and its parameter's structural collection as
; different carriers. Only the constructor receives its algebra.
(= (gslt:transform-carrier-options $all $category $element $algebra)
   (case $algebra
     (((algebra $flatten $unit)
       ; Flattening splices a carrier into its own elements. Naming the
       ; empty collection needs only a unit of the result sort.
       (if (or (not $flatten) (== $element (tbase $category)))
           (case (gslt:transform-unit $all $category $unit)
             (((Unit $checked) (Options $flatten $checked))
              ($issue $issue)))
           (gslt:invalid "the declared algebra needs a homogeneous carrier" $category)))
      ($other (Options False none)))))

(= (gslt:transform-algebras $all $terms $body)
   (gslt:carrier-declarations modulo $all $terms $body))
; Inspect written syntax before taking the quotient. A flattening law
; would let every term match its own singleton wrapper indefinitely.
(= (gslt:carrier-line written $label $kind $element $flatten $unit)
   (CollectionSort $label $kind $element False none))
(= (gslt:carrier-line modulo $label $kind $element $flatten $unit)
   (CollectionSort $label $kind $element $flatten $unit))
(= (gslt:carrier-declarations $view $all LNil $body) (Algebras $body))
(= (gslt:carrier-declarations $view $all (LCons (grule $label $category $params $algebra $representation) $rest) $body)
   (case (gslt:bare-carrier (grule $label $category $params $algebra $representation))
     (((some ($kind $element))
       (case (gslt:transform-carrier-options $all $category $element $algebra)
         (((Options $flatten $unit)
           (gslt:carrier-declarations $view $all $rest
             (gslt:emit $body (gslt:carrier-line $view $label $kind $element $flatten $unit))))
          ($issue $issue))))
      (none (case $algebra
        (((algebra $flatten $unit) (gslt:invalid "a wrapped algebra needs a carrier declaration at its constructor" $label))
         ($other (gslt:carrier-declarations $view $all $rest $body))))))))

(= (gslt:site-formation $left $right left $path) (gslt:lookup-type $left $path))
(= (gslt:site-formation $left $right right $path) (gslt:lookup-type $right $path))

(= (gslt:site-typing-error $lhs $rhs $left $right $deps LNil) none)
(= (gslt:site-typing-error $lhs $rhs $left $right $deps (LCons (occurrence $name $side $path $args) $rest))
   (let* (($pattern (if (== $side left) $lhs $rhs))
          ($occurrence (gslt:occurrence-at-path $pattern $path LNil))
          ($types ((gslt:site-formation $left $right $side $path)
                    (gslt:dependencies? (spec $deps LNil) $name) $occurrence)))
     (case $types
       ((((some (FreeSort $type $bound)) (some $sorts) (some ($name $scope)))
         (if (gslt:arguments-typed-in $scope $bound $args $sorts)
             (gslt:site-typing-error $lhs $rhs $left $right $deps $rest)
             (some ($name $side $path))))
        ($other (some ($name $side $path)))))))

; Recovering a binding from a higher-order pattern inverts its arguments.
; RuleBinding.variableSpine? needs distinct positions for that inverse.
; Instantiating a value already recovered need not invert anything.
(= (gslt:repeated-argument $side LNil) none)
(= (gslt:repeated-argument $side (LCons (occurrence $name $port $path $args) $rest))
   (if (and (== $side $port) (not (== (gslt:dedup $args) $args)))
       (some ($name $port $path))
       (gslt:repeated-argument $side $rest)))

(= (gslt:check-binding-sites $kind $lhs $rhs $left $right $deps $sites)
   (case (gslt:site-typing-error $lhs $rhs $left $right $deps $sites)
     (((some $site) (gslt:bad (if (== $kind equation) "an equation binder argument has the wrong sort"
                                                       "a rewrite binder argument has the wrong sort") $site))
      (none
       (case (gslt:repeated-argument left $sites)
         ((none none)
          ((some $site)
           (if (== $kind rewrite)
               (gslt:bad "a rewrite pattern repeats a binder argument" $site)
               (case (gslt:repeated-argument right $sites)
                 ((none none)
                  ((some $other) (gslt:bad "both equation patterns repeat binder arguments" ($site $other)))))))))))))

(= (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding)
   (gslt:equation-in (literal:at $language (equation $name)) $name $types $premises $lhs $rhs $binding))
; A constructor position or a premise gives an undeclared parameter its
; sort, and a bare variable takes the sort of the other side. Two bare
; variables give each other none. The same variable on both sides is
; equal to itself at every sort.
(= (gslt:unsorted-side $language $types $premises $left $right)
   (case ($left $right)
     ((((fvar $x) (fvar $y))
       (let $schema (schema $types $premises $left $right)
         (if (or (== $x $y)
                 (or (not (== (gslt:end-sorts $language $schema LNil $left) LNil))
                     (not (== (gslt:end-sorts $language $schema LNil $right) LNil))))
             none (some $x))))
      ($_ none))))
(= (gslt:equation-in $language $name $types $premises $lhs $rhs $binding)
   (case (gslt:unsorted-side $language $types $premises $lhs $rhs)
     ((none
       (case (gslt:reading-plan equation $language $types $lhs $rhs $premises)
         (((gslt:plan $calls $mask $seen $read)
           (gslt:form-equation-at $language (equation $name $types $premises $lhs $rhs $binding)
             (gslt:plan $calls $mask $seen $read)
             (literal:formation (equation $name) homogeneous $language $types $read $lhs $rhs)))
          ($bad $bad))))
      ((some $var) (gslt:bad "an equation between two variables needs a declared sort" $var)))))

; Every endpoint pair has exactly one reading, determined by its sort.
; A marked pair becomes a judgment. Only the remaining pairs contribute
; to structural equality.
(= (gslt:equation-roles $formations LNil) (Alternatives LNil LNil))
(= (gslt:equation-roles $formations (LCons $here $rest))
   (let* (((EquationInstance $type $views $from $to $goals $schema) $here)
          ((Alternatives $ordinary $marked) (gslt:equation-roles $formations $rest)))
     (case (gslt:formation-for $formations $type)
       ((none (Alternatives (LCons $here $ordinary) $marked))
        ((some $conv) (Alternatives $ordinary (LCons (FormedEquation $conv $views $schema $goals) $marked)))))))

(= (gslt:law-readings $language $formations (equation $name $types $premises $lhs $rhs $binding))
   (let $instances (gslt:dedup (gslt:tuple-list (collapse
                    (gslt:equation-instance $language $name $types $premises $lhs $rhs $binding))))
     (case $instances
       ((LNil (gslt:invalid "the sorts in this equation do not fit, or a name in it has none" $name))
        ($cases (case (gslt:bad-in $cases)
          ((none (gslt:equation-roles $formations $cases))
           ((some (gslt:bad $reason $detail)) (gslt:invalid $reason ($name $detail))))))))))

(= (gslt:formation-for $formations $type)
   (case $type (((tbase $sort) (gslt:lookup-type $formations $sort)) ($composite none))))

; Read the selected binder spines as applications in the rule syntax.
; The same occurrence declarations drive the notation renderer and this
; reading into ordinary inference schemas.
(= (gslt:explicit-rule-pattern $rule $view $side $depth $path $term)
   (gslt:pattern-in-view (explicit $rule) $view $side $depth $path $term))
(= (gslt:variable-in-view (explicit $rule) $side $path $name $depth)
   (case (gslt:transform-spine $rule $side $path $name $depth)
     (((some LNil) (fvar $name))
      ((some $args) (apply invoke (LCons (fvar $name) $args)))
      (none (gslt:bad "undeclared binder dependency" $name)))))

(= (gslt:spine-type LNil $type) $type)
(= (gslt:spine-type (LCons $argument $rest) $type)
   (tarrow $argument (gslt:spine-type $rest $type)))

(= (gslt:explicit-rule-context $spec LNil) LNil)
(= (gslt:explicit-rule-context $spec (LCons ($name $type) $rest))
   (LCons ($name (gslt:spine-type (gslt:get-or (gslt:dependencies? $spec $name) LNil) $type))
     (gslt:explicit-rule-context $spec $rest)))

(= (gslt:conversion-variables LNil) LNil)
(= (gslt:conversion-variables (LCons ($name $type) $rest))
   (LCons (fvar $name) (gslt:conversion-variables $rest)))

(= (gslt:at-binders $name $depth)
   (if (== $depth 0) (fvar $name)
       (apply invoke (LCons (fvar $name) (gslt:reverse (gslt:capture-spine $depth $depth))))))

(= (gslt:direct-edge $a $b $s $t) (proving "~>" $a $b $s $t))

(= (gslt:open-guard LNil $goal) $goal)
(= (gslt:open-guard (LCons $sort $sorts) $goal)
   (gslt:open-guard $sorts (opening "x" $sort (LCons $goal LNil))))

; A contextual step on a captured body introduces its own parameters
; before asking for the child proof.
(= (gslt:rule-condition $edge $lang $ctx $rule $p)
   (case $p
     (((step (fvar $x) (fvar $y))
       (let* (((rewrite $_ $_1 $_2 $_3 $_4 $spec) $rule)
              ($bound (gslt:get-or (gslt:dependencies? $spec $x) LNil))
              ($depth (gslt:length $bound))
              ((some $a) (gslt:lookup-type $ctx $x))
              ((some $b) (gslt:lookup-type $ctx $y)))
         (gslt:open-guard $bound ($edge $a $b
                     (gslt:at-binders $x $depth) (gslt:at-binders $y $depth)))))
      ((scoped $binders $type $s $t)
       (let $n (gslt:length $binders)
         (gslt:open-guard $binders ($edge $type $type
           (gslt:explicit-rule-pattern $rule LNil premise $n LNil $s)
           (gslt:explicit-rule-pattern $rule LNil premise $n LNil $t)))))
      ((scoped-path $binders $a $b $s $t)
       (let $n (gslt:length $binders)
         (gslt:open-guard $binders (proving "~>*" $a $b
           (gslt:explicit-rule-pattern $rule LNil premise $n LNil $s)
           (gslt:explicit-rule-pattern $rule LNil premise $n LNil $t)))))
      ((step $left $right)
       (let (Formation $from $to $inferred $a $b) (gslt:step-formation $lang $ctx LNil LNil $left $right)
         ($edge $from $to (gslt:explicit-rule-pattern $rule $a premise 0 LNil $left)
                           (gslt:explicit-rule-pattern $rule $b premise 0 LNil $right))))
      ((path $left $right)
       (let (Formation $from $to $inferred $a $b) (gslt:step-formation $lang $ctx LNil LNil $left $right)
         (proving "~>*" $from $to (gslt:explicit-rule-pattern $rule $a premise 0 LNil $left)
                                   (gslt:explicit-rule-pattern $rule $b premise 0 LNil $right))))
      ((query $head $args) (judgment $head (gslt:arguments-in-view (explicit $rule) LNil premise 0 LNil 0 $args))))))

; A support test or a universal condition is checked on the actual
; assignment in both projections. Record no fabricated subproof of
; such a test. Keep its already checked scopes and occurrence arguments.
(= (gslt:rule-conditions $edge $lang $ctx $rule LNil LNil) LNil)
(= (gslt:rule-conditions $edge $lang $ctx $rule LNil (LCons $form $forms))
   (LCons (RuleTest $form) (gslt:rule-conditions $edge $lang $ctx $rule LNil $forms)))
(= (gslt:rule-conditions $edge $lang $ctx $rule (LCons $p $ps) (LCons $form $forms))
   (let $tail (gslt:rule-conditions $edge $lang $ctx $rule $ps $forms)
     (case $p
       (((gslt:inhabits $_) (LCons (RuleTest $form) $tail))
        ((fresh $_ $_1) (LCons (RuleTest $form) $tail))
        ((allof $_ $_1 $_2) (LCons (RuleTest $form) $tail))
        ((query $head $args)
         (let (language $_ $types $_1 $_2 $_3) $lang
           (if (== (gslt:lookup-type (gslt:declared-calls $types) $head) none)
               (LCons (RuleTest $form) $tail)
               (LCons (gslt:rule-condition $edge $lang $ctx $rule $p) $tail))))
        ($other (LCons (gslt:rule-condition $edge $lang $ctx $rule $other) $tail))))))

; A typed equation is a rule of the authored conversion. Both sides
; must be formed at the same indices before the rule can return.
(= (gslt:formation-equation $language (FormedEquation (Conversion $j $in $out $indices) (Views $from $to) $rule $goals))
   (let* (((rewrite $name $context $premises $raw-left $raw-right $spec) $rule)
          ($left (gslt:explicit-rule-pattern $rule $from left 0 LNil $raw-left))
          ($right (gslt:explicit-rule-pattern $rule $to right 0 LNil $raw-right))
          ($formals (gslt:conversion-formals $indices 0 (gslt:context-names $context)))
          ($args (gslt:conversion-variables $formals))
          ($conditions (gslt:rule-conditions gslt:direct-edge $language $context $rule $premises $goals))
          ($lhs (judgment $j (LCons $left (LCons $left $args))))
          ($rhs (judgment $j (LCons $right (LCons $right $args))))
          ($claim (judgment $j (LCons $left (LCons $right $args)))))
     (case (gslt:bad-in ($left $right $conditions))
       ((none (dinference $name (gslt:append (gslt:explicit-rule-context $spec $context) $formals) (gslt:append $conditions
                (LCons $lhs (LCons $rhs LNil))) $claim))
        ((some $bad) $bad)))))

(= (gslt:formation-inferences $language LNil $tail) $tail)
(= (gslt:formation-inferences $language (LCons $head $rest) $tail)
   (LCons (gslt:formation-equation $language $head) (gslt:formation-inferences $language $rest $tail)))

(= (gslt:read-equation-laws $language $formations LNil) (EquationLaws LNil LNil))
(= (gslt:read-equation-laws $language $formations (LCons $rule $rest))
   (case (gslt:law-readings $language $formations $rule)
     (((Alternatives $ordinary $marked)
       (case (gslt:read-equation-laws $language $formations $rest)
         (((EquationLaws $structural $typed)
           (let $laws (gslt:formation-inferences $language $marked $typed)
             (case (gslt:bad-in $laws)
               ((none (EquationLaws (if (== $ordinary LNil) $structural (LCons $rule $structural)) $laws))
                ((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))))))
          ($other $other))))
      ($other $other))))

(= (gslt:read-formation-equations $language LNil) (ConversionLaws $language LNil))
(= (gslt:read-formation-equations (language $name $types $terms $equations $rules) (LCons $f $fs))
   (case (gslt:read-equation-laws (language $name $types $terms $equations $rules)
           (LCons $f $fs) $equations)
     (((EquationLaws $structural $typed) (ConversionLaws (language $name $types $terms $structural $rules) $typed))
      ($problem $problem))))

(= (gslt:formation-at-any LNil $formations) False)
(= (gslt:formation-at-any (LCons $sort $rest) $formations)
   (or (not (== (gslt:lookup-type $formations $sort) none))
       (gslt:formation-at-any $rest $formations)))

(= (gslt:transform-congruence-ports $formations $label $port LNil $body) $body)
(= (gslt:transform-congruence-ports $formations $label $port (LCons $parameter $rest) $body)
   (let* (((some $type) (gslt:parameter-type $parameter))
          ($text (if (gslt:formation-at-any (gslt:base-sorts $type) $formations)
                     $body
                     (gslt:emit $body (CongruencePort $label $port $parameter $type)))))
     (gslt:transform-congruence-ports $formations $label (+ $port 1) $rest $text)))

(= (gslt:transform-language $language) (gslt:transform-language-at $language LNil LNil))
(= (gslt:supported $lang LNil) $lang)
(= (gslt:supported (language $name $types $terms $equations $rules) (Supply $sorts $roots))
   (if (and (== $sorts LNil) (== $roots LNil))
       (language $name $types $terms $equations $rules)
       (let $new
         (case $types
           (((PreparedTypes $raw $idx) (PreparedTypes (Supported $raw $sorts $roots) $idx))
            ($plain (Supported $plain $sorts $roots))))
         (language $name $new $terms $equations $rules))))
(= (gslt:transform-language-at $language $formations $support)
   (if (== $formations LNil)
       (gslt:transform-theory-at $language (gvalue LNil LNil LNil LNil LNil) LNil $support)
       (gslt:invalid "a formation needs its source judgments" $formations)))

(= (gslt:compile-transform $path $theory $library)
   (gslt:reply-or-hold (gslt:compile-entry $path $theory $library () ())
      gslt:compile-transform ($path $theory $library)))

(= (gslt:compile-transform-using-notation $path $theory $library $notation)
   (gslt:reply-or-hold (gslt:compile-entry $path $theory $library () $notation)
      gslt:compile-transform-using-notation ($path $theory $library $notation)))

; Observations are (judgment-name (zero-based input positions ...)) pairs.
; They choose a way to ask for a derivation of the same authored judgments.
(= (gslt:compile-transform-observing $path $theory $library $observations)
   (gslt:reply-or-hold (gslt:compile-entry $path $theory $library $observations ())
      gslt:compile-transform-observing ($path $theory $library $observations)))
(= (gslt:compile-transform-in $path $selection $library $observations $notation)
   (gslt:reply-or-hold (gslt:compile-entry $path $selection $library $observations $notation)
      gslt:compile-transform-in ($path $selection $library $observations $notation)))
(= (gslt:compile-entry $path $selection $library $observations $notation)
   (let (Selected $theory $terms) (gslt:selection $selection)
     (if (or (== $terms ()) (== $notation ()))
         (gslt:compile-selected $path $theory $library $observations (if (== $terms ()) $notation $terms))
         (gslt:invalid "term notation supplied twice" $theory))))

; A theory application has a quoted name as its head. The symbol using
; binds a notation to the whole selected entry, including its imports.
(= (gslt:selection $entry)
   (case $entry
     (((using $theory $terms) (Selected $theory $terms))
      ($plain (Selected $plain ())))))

; An interpretation chooses which representatives a recursive premise
; may see. The outer step still ranges over the full equation class.
; Both choices are compiled into ordinary scoped requests.
(= (gslt:internal-reading $mode)
   (case $mode
     ((equational equational) (presentation presentation)
      ((presented $listing)
       (if (== (get-metatype $listing) Expression) (reading:listing $listing)
           (gslt:bad "expected a presentations declaration" $listing)))
      ($bad (gslt:bad "expected a reading of recursive premises" $bad)))))
(= (gslt:with-internal $mode (gvalue $items $ex $os $cs $nt))
   (let $item (gslt:new-item interpretation internal "premises" $mode)
     (gvalue (LCons $item $items) $ex $os $cs $nt)))
(= (gslt:compiler-page $path $theory $library)
   (case $theory
     (((internal $reading $entry)
       (case (gslt:internal-reading $reading)
         (((gslt:bad $why $bad) (gslt:invalid $why $bad))
          ($mode
           (case (gslt:read-theory-file $path $entry $library)
             (((gslt:theory-document $name $value $blocks)
               (gslt:theory-document $name (gslt:with-internal $mode $value) $blocks))
              ($issue $issue)))))))
      ; A document that is read already, as live:document makes one of a space.
      ($other (case $path (((gslt:theory-document $name1 $value1 $blocks1) $path) ($_ (gslt:read-theory-file $path $theory $library))))))))
(= (gslt:compile-selected $path $theory $library $observations $notation)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:program-presentation $name $value $notation $blocks)
         (((Presentation $language $named)
           (case $observations
             (((FinalSpace $initial) (gslt:outcome-program $language $named $initial))
              (CheckedPorts (gslt:checked-declarations $language $named LNil))
              ($ports (if (== (get-metatype $ports) Expression)
                          (gslt:transform-theory-observing $language $named (gslt:tuple-list $ports))
                          (gslt:invalid "expected a list of judgment observations" $ports))))))
          ($bad $bad))))
      ($issue $issue))))

; A caller inspecting the authored declarations can compile that very value.
(= (gslt:transform-presentation $name $value $notation)
   (case (gslt:transform-reading $name $value $notation)
     (((Ok $presentation $_) $presentation) ($bad $bad))))

(= (gslt:transform-reading $name $value $notation)
   (case (if (== $notation ()) (Ok $value) (gslt:notation-theory $value $notation))
     (((Ok $interpreted) (gslt:presentation-reading $name $interpreted))
      ((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
      ($bad $bad))))

(= (gslt:transform-object $pattern)
   (let $term (gslt:transform-pattern object right LNil LNil $pattern)
     (case (gslt:bad-in $term)
       ((none (gslt:transform-text $term)) ((some $bad) $bad)))))

; A parameter used as a sort index denotes the very same rigid free
; object as its term occurrence. Later domains can depend on earlier ones.
(= (gslt:rigid-environment $context)
   (gslt:rigid-bindings $context LNil LNil))
(= (gslt:rigid-endpoint-sorts $env $from $to)
   (gslt:transform-endpoint-sorts LNil (gslt:edit-type $env 0 $from) (gslt:edit-type $env 0 $to)))

(= (gslt:rigid-bindings LNil $names $values) (InstantiateFormals $names $values))
(= (gslt:rigid-bindings (LCons ($name $type) $rest) $names $values)
   (let $domain (gslt:edit-type (InstantiateFormals $names $values) 0 $type)
     (gslt:rigid-bindings $rest (LCons $name $names) (LCons (rigid-index $domain $name) $values))))

; Formation works in the original context. Close only the sorts used
; for display, after the operation and carrier choices have been made.
(= (gslt:rigid-annotations $env LNil) LNil)
(= (gslt:rigid-annotations $env (LCons ($path $role) $rest))
   (let $closed (case $role
                  (((FreeSort $type $bound) (FreeSort (gslt:edit-type $env 0 $type) $bound))
                   ((Structural $element) (Structural (gslt:edit-type $env 0 $element)))
                   ($other $other)))
     (LCons ($path $closed) (gslt:rigid-annotations $env $rest))))

(= (gslt:transform-object-at $language $type $free $pattern)
   (gslt:object-in $language $type $free (gslt:rigid-environment $free) $pattern))
(= (gslt:object-in $language $type $free $env $pattern)
   (let $objects (gslt:dedup (gslt:tuple-list (collapse
     (let* (($annotations (gslt:carrier-annotations $language $free LNil LNil $type $pattern))
            ($roles (gslt:rigid-annotations $env $annotations))
            ($term (gslt:transform-pattern (formed object $roles) right LNil LNil $pattern)))
       (case (gslt:bad-in $term)
         ((none (gslt:transform-text $term)) ((some $bad) $bad)))))))
     (gslt:unique-object $objects $type)))

(= (gslt:transform-sort-list LNil) LNil)
(= (gslt:transform-sort-list (LCons $type $types))
   (LCons (gslt:type-tree LNil $type) (gslt:transform-sort-list $types)))

(= (gslt:transform-tuple-fields $language $reader $free LNil LNil) LNil)
(= (gslt:transform-tuple-fields $language $reader $free (LCons $type $types) (LCons $field $fields))
   (let $value (gslt:transform-object-at $language $type $free (gslt:read-term $reader $language $field))
     (case $value
       (((gslt:invalid $why $detail) (LCons (gslt:bad $why $detail) LNil))
        ($text (LCons (token $text) (gslt:transform-tuple-fields $language $reader $free $types $fields)))))))
(= (gslt:transform-tuple-fields $language $reader $free LNil (LCons $field $fields))
   (LCons (gslt:bad "a relation tuple has too many fields" $field) LNil))
(= (gslt:transform-tuple-fields $language $reader $free (LCons $type $types) LNil)
   (LCons (gslt:bad "a relation tuple is missing a field" $type) LNil))

(= (gslt:transform-tuples $language $reader $free $types LNil) LNil)
(= (gslt:transform-tuples $language $reader $free $types (LCons $tuple $tuples))
   (LCons (form (LCons (token "tuple") (gslt:transform-tuple-fields $language $reader $free $types $tuple)))
     (gslt:transform-tuples $language $reader $free $types $tuples)))

; Relation data belongs to the calling environment. Its tuples use the
; same term reader and formation as the input to a program.
(= (gslt:transform-relation-table $language $name $types $free $tuples)
   (let* (($rows (gslt:transform-tuples $language (gslt:pattern-reader) $free $types $tuples))
          ($sorts (form (LCons (token "sorts") (gslt:transform-sort-list $types))))
          ($table (form (LCons (token "relation-table") (LCons (token (repr $name)) (LCons $sorts $rows))))))
     (case (gslt:bad-in $table)
       ((none (gslt:transform-text $table))
        ((some (gslt:bad $why $detail)) (gslt:invalid $why $detail))))))

; Claims use the same Pattern grammar and constructor occurrences as a rule.
; Attach their explicit instances to an ordinary Transform program. Closing
; the reader here lets a client submit a whole batch in one presentation.

(= (gslt:claim-term $reader $lang $text)
   (case (gslt:read-term $reader $lang $text)
     (((gslt:invalid $why $where) (gslt:bad $why $where))
      ($term $term))))
(= (gslt:claim-terms $reader $lang LNil) LNil)
(= (gslt:claim-terms $reader $lang (LCons $text $rest))
   (LCons (gslt:claim-term $reader $lang $text) (gslt:claim-terms $reader $lang $rest)))
(= (gslt:read-claim $reader $lang $claim)
   (case $claim
     (((prove $s $op $t)
       (if (gslt:member $op (gslt:tuple-list ("~>" "~>*" "=")))
           (compare $op (gslt:claim-term $reader $lang $s) (gslt:claim-term $reader $lang $t))
           (gslt:bad "a proof uses ~>, ~>* or =" $op)))
      ((derive $j $args)
       (if (== (get-metatype $args) Expression)
           (judgment $j (gslt:claim-terms $reader $lang (gslt:tuple-list $args)))
           (gslt:bad "a judgment needs a list of arguments" $args)))
      ((outgoing $s) (observe "outgoing" (gslt:claim-term $reader $lang $s)))
      ((derivations $s) (observe "derivations" (gslt:claim-term $reader $lang $s)))
      ($other (gslt:bad "expected a proof, judgment or observation" $claim)))))

; A supplied sort is part of the mathematical question. Parse it with
; the same grammar as a declaration, then check it against that signature.
(= (gslt:claim-sort-in $types $type)
   (case $type
     (((tbase $name) (gslt:member $name $types))
      ((tarrow $a $b) (and (gslt:claim-sort-in $types $a) (gslt:claim-sort-in $types $b)))
      ((tmulti $t) (gslt:claim-sort-in $types $t))
      ((tcoll $k $t) (gslt:claim-sort-in $types $t))
      ($other False))))
(= (gslt:claim-sort-code none $lang $type)
   (if (gslt:claim-sort-in (gslt:language-types $lang) $type)
       $type (gslt:bad "undeclared sort in a claim" $type)))
(= (gslt:claim-sort-code (some (Signature $kind $ks $ops $js $outer)) $lang $type)
   (scheme:code $ks LNil $type))
(= (gslt:claim-sort $signature $lang $text)
   (if (== (get-type $text) String)
       (case (gslt:category-reader "TypeExpr")
         (((gslt:reader $parser)
           (let* (($result (langdef:parse-authored-text $parser $text))
                  ($closed (langdef:close-authored-parser $parser)))
             (case $result
               (((LangDef:AuthoredParseAccepted $id $h1 $h2 ($tree))
                 (gslt:claim-sort-code $signature $lang (gslt:type $tree)))
                ($other (gslt:bad "a claim sort does not parse" $text))))))
          ((gslt:invalid $why $where) (gslt:bad $why $where))))
       (gslt:bad "a claim sort is written in the module notation" $text)))
(= (gslt:claim-sorts $signature $lang LNil) LNil)
(= (gslt:claim-sorts $signature $lang (LCons $text $more))
   (LCons (gslt:claim-sort $signature $lang $text) (gslt:claim-sorts $signature $lang $more)))

; The selected sorts restrict the endpoints. Extra sorts enlarge the
; finite supply for undetermined parameters, including those hidden
; inside an application. They never select a witness.
(= (gslt:request $reader $lang $sig $mode $extra $at $claim)
   (case $claim
     (((compatible $goal)
       (gslt:request $reader $lang $sig compatible $extra $at $goal))
      ((over $sorts $goal)
       (if (== (get-metatype $sorts) Expression)
           (gslt:request $reader $lang $sig $mode
              (gslt:append (gslt:claim-sorts $sig $lang (gslt:tuple-list $sorts)) $extra) $at $goal)
           (gslt:bad "over takes a list of sorts" $sorts)))
      ((at $type $goal)
       (if (== $at none)
           (let $pair (case $type
                  (((sorts $a $b) (Endpoints (gslt:claim-sort $sig $lang $a) (gslt:claim-sort $sig $lang $b)))
                   ($one (let $t (gslt:claim-sort $sig $lang $one) (Endpoints $t $t)))))
             (gslt:request $reader $lang $sig $mode $extra $pair $goal))
           (gslt:bad "a claim has one sort ascription" $goal)))
      ($ordinary (Request $mode $extra $at (gslt:read-claim $reader $lang $ordinary))))))

(= (gslt:requested-sorts none $extra) $extra)
(= (gslt:requested-sorts (Endpoints $a $b) $extra) (LCons $a (LCons $b $extra)))
(= (gslt:support-types none $codes) (gslt:sort-support $codes))
(= (gslt:support-types (some $sig) $codes) (gslt:sort-support (gslt:indexed-types $codes)))
(= (gslt:finite-root $term)
   (case $term
     (((apply invoke $args) False)
      ((apply $f $args) True)
      ((coll $k (LCons $first $more) $tail) (gslt:finite-root $first))
      ($other False))))
(= (gslt:plain-request none (compare $op $s $t))
   (let $finite (if (== $op "=") (or (gslt:finite-root $s) (gslt:finite-root $t))
                                  (and (gslt:finite-root $s) (gslt:finite-root $t)))
     (Answers $finite (LCons (compare $op $s $t) LNil))))
(= (gslt:plain-request none (observe $op $s))
   (Answers (gslt:finite-root $s) (LCons (observe $op $s) LNil)))
(= (gslt:plain-request none (judgment $j $args)) (Answers True (LCons (judgment $j $args) LNil)))
(= (gslt:plain-request (Endpoints $a $b) (compare $op $s $t))
   (Answers True (LCons (proving $op $a $b $s $t) LNil)))
(= (gslt:plain-request (Endpoints $a $b) (observe $op $s))
   (Answers True (LCons (at-sort $op $a $s) LNil)))

; Solve the signature constraints once. Every occurrence of a remaining
; parameter receives the same choice, including the copies in the result.
(= (gslt:ground-sorts LNil) LNil)
(= (gslt:ground-sorts (LCons ($name (Kind $code $arity)) $more))
   (let $rest (gslt:ground-sorts $more)
     (if (== $arity 0) (LCons (apply $code LNil) $rest) $rest)))
(= (gslt:implicit-sorts $term)
   (case $term
     (((LVar $id $level) (LCons $term LNil))
      ($other (if (and (== (get-metatype $term) Expression) (not (== $term ())))
                  (let ($head $tail) (decons-atom $term)
                    (gslt:append (gslt:implicit-sorts $head) (gslt:implicit-sorts $tail)))
                  LNil)))))
(= (gslt:sort-instances $over $value LNil $subst) (logic:walk-deep $subst $value))
(= (gslt:sort-instances $over $value (LCons $var $more) $subst)
   (let* (($choice (gslt:choose-formation $over))
          ((OkS $next $n) (logic:unify $var $choice $subst 0)))
     (gslt:sort-instances $over $value $more $next)))

(= (gslt:ascribe none $a $b $cs) $cs)
(= (gslt:ascribe (Endpoints $x $y) $a $b $cs) (LCons (same $a $x) (LCons (same $b $y) $cs)))
(= (gslt:claim-constraints $sig $at (compare $op $s $t))
   (let (Ends $a $b $lhs $rhs $cs) (scheme:endpoints $sig LNil LNil claim $s $t)
     (Constraint (apply (compare $op) (LCons $a (LCons $b (LCons $lhs (LCons $rhs LNil)))))
           (gslt:ascribe $at $a $b (LCons (scheme:endpoint-constraint $op $a $b) $cs)))))
(= (gslt:claim-constraints $sig $at (judgment $j $args))
   (let (Conditions (judgment $head $terms) $cs)
        (scheme:infer-call $sig claim $j (scheme:arguments $sig LNil LNil claim 0 $args))
     (Constraint (apply (judgment $head) $terms) $cs)))
(= (gslt:claim-constraints $sig $at (observe $op $term))
   (let (Typed $a $t $cs) (scheme:term $sig LNil LNil claim $term)
     (Constraint (apply (observe $op) (LCons $a (LCons $t LNil))) (gslt:ascribe $at $a $a $cs))))
(= (gslt:read-instance (apply (compare $op) (LCons $a (LCons $b (LCons $l (LCons $r LNil))))))
   (proving $op (gslt:indexed-type $a) (gslt:indexed-type $b) $l $r))
(= (gslt:read-instance (apply (judgment $j) $args)) (judgment $j $args))
(= (gslt:read-instance (apply (observe $op) (LCons $a (LCons $t LNil))))
   (at-sort $op (gslt:indexed-type $a) $t))
(= (gslt:proposals none $over $at $goal)
   (let $terms (case $goal
           (((compare $op $s $t) (LCons $s (LCons $t LNil)))
            ((observe $op $s) (LCons $s LNil))
            ((judgment $j $args) $args)))
     (case (gslt:bad-in (gslt:edit-patterns (CheckRule LNil) 0 $terms))
       (((some $error) $error)
        (none (gslt:plain-request $at $goal))))))
(= (gslt:proposals (some $sig) $over $at $goal)
   (let (Constraint $term $cs) (gslt:claim-constraints $sig $at $goal)
     (case (gslt:bad-in ($term $cs))
       (((some $why) $why)
        (none (case (scheme:solve $cs LNil)
          (((Ok $subst)
            (let $value (logic:walk-deep $subst $term)
              (if (logic:is-ground LNil $value)
                  (Answers True (LCons (gslt:read-instance $value) LNil))
                  (let* (((Signature $kind $ks $ops $js $outer) $sig)
                         ($support (gslt:dedup (gslt:append (gslt:ground-sorts $ks) $over)))
                         ($vars (gslt:dedup (gslt:implicit-sorts $value))))
                    (Answers False (gslt:tuple-list (collapse
                      (gslt:read-instance (gslt:sort-instances $support $value $vars LNil)))))))))
           ($bad $bad))))))))

; The two interfaces share every formation and carrier choice. Only
; the final request and its receiver depend on the kind of observation.
(= (claim:endpoint actions $mode $lang $declared $op $a $b $left $right)
   (token (gslt:check-endpoint $mode $lang $declared $op $a $b
              (gslt:transform-text $left) (gslt:transform-text $right))))
(= (claim:judgment actions $body)
   (let $call (gslt:step-call (gslt:premise-call $body))
     (gslt:binary-form "goal" $call (gslt:unary-form "@" (gslt:unary-form "answer" $call)))))
(= (claim:observe actions $mode "outgoing" $type $term)
   (token (gslt:format "({} (sorts {} $result) (e. {}) (r. (@ (answer (@apply r unit)))))"
            (claim:focus $mode) (gslt:transform-type $type) (gslt:transform-text $term))))
(= (claim:observe actions $mode "derivations" $type $term)
   (token (gslt:format "(record-step {} {} {})" $mode (gslt:transform-type $type) (gslt:transform-text $term))))

(= (gslt:claim-proof $view $mode $lang $declared $op $s $t (Formation $a $b $ctx $l $r))
   (let* (($left (gslt:transform-pattern (formed object $l) right LNil LNil $s))
          ($right (gslt:transform-pattern (formed object $r) right LNil LNil $t)))
     (case (gslt:bad-in ($left $right))
       (((some $bad) $bad)
        (none (Question (LCons $a (LCons $b LNil))
                (claim:endpoint $view $mode $lang $declared $op $a $b $left $right)))))))
(= (gslt:claim-form $view $mode $lang $declared (proving $op $a $b $s $t))
   (gslt:claim-proof $view $mode $lang $declared $op $s $t
     (gslt:formation-at (if (== $op "=") homogeneous directional) directional $lang LNil LNil LNil $s $t $a $b)))
(= (gslt:claim-form $view $mode $lang $declared (judgment $j $args))
   (let $body (gslt:write-judgment-call-in readings $lang $declared LNil LNil True (judgment $j $args))
     (case (gslt:bad-in $body)
       (((some $bad) $bad)
        (none (Question LNil (claim:judgment $view $body)))))))
(= (gslt:claim-form $view $mode $lang $declared (at-sort $op $type $value))
   (let* (($terms (gslt:language-term-index $lang))
          ($names (gslt:occurrences $terms LNil $type $value))
          ($schema (schema LNil LNil $value $value))
          ($context (gslt:choose-formation (gslt:formation-contexts directional $lang $schema $names)))
          ($info (gslt:carrier-annotations $lang $context LNil LNil $type $value))
          ($term (gslt:transform-pattern (formed object $info) right LNil LNil $value)))
     (case (gslt:bad-in $term)
       (((some $bad) $bad)
        (none (Question (LCons $type LNil) (claim:observe $view $mode $op $type $term)))))))
(= (gslt:claim-form $view $mode $lang $declared (compare $op $s $t))
   (let $m (if (== $op "=") homogeneous directional)
     (gslt:claim-proof $view $mode $lang $declared $op $s $t (gslt:rule-formation $m directional $lang LNil LNil LNil $s $t))))
(= (gslt:claim-form $view $mode $lang $declared (observe $op $s))
   (let* (($types (gslt:formation-candidates $lang LNil LNil $s))
          ($type (gslt:choose-formation (if (== $types LNil)
                     (gslt:base-types (gslt:language-types $lang)) $types))))
     (gslt:claim-form $view $mode $lang $declared (at-sort $op $type $s))))

; Only the outer observation sees the compatible closure. The selected
; reading of each premise retains its declared frames.
(= (gslt:request-error $mode $at $goal)
   (case $goal
     (((judgment $j $args)
       (if (== $mode compatible) (gslt:bad "compatible takes a reduction" $goal)
           (if (== $at none) none (gslt:bad "a judgment has its own telescope" $j))))
      ((compare "=" $s $t)
       (if (== $mode compatible) (gslt:bad "compatible takes a reduction" $goal)
           (gslt:single-sort $at)))
      ((observe $op $s) (gslt:single-sort $at))
      ($other none))))
(= (gslt:single-sort none) none)
(= (gslt:single-sort (Endpoints $a $b))
   (if (gslt:same-type $a $b) none (gslt:bad "expected a common sort" ($a $b))))
(= (gslt:reading-types LNil) LNil)
(= (gslt:reading-types (LCons (Question $sorts $form) $more))
   (gslt:append $sorts (gslt:reading-types $more)))
(= (gslt:reading-texts LNil) LNil)
(= (gslt:reading-texts (LCons (Question $sorts $form) $more))
   (LCons (gslt:transform-text $form) (gslt:reading-texts $more)))

; Keep one group per source claim. Closed singleton groups have the
; ordinary observation text. Open groups are finite prefixes, even
; when no instance at the currently supplied sorts exists.
(= (gslt:group-readings False $forms $goal) (open-readings $forms))
(= (gslt:group-readings True LNil $goal) (gslt:bad "no formation for this claim" $goal))
(= (gslt:group-readings True (LCons $text LNil) $goal) $text)
(= (gslt:group-readings True (LCons $x (LCons $y $tail)) $goal)
   (readings (LCons $x (LCons $y $tail))))
(= (gslt:claim-forms $view $lang $declared $sig (Request $mode $extra $at $goal))
   (case (gslt:request-error $mode $at $goal)
     ((none
       (let* (($codes (gslt:requested-sorts $at $extra))
              ($support (gslt:dedup (gslt:support-types $sig $codes))))
         (case (gslt:proposals $sig $codes $at $goal)
           (((Answers $finite $items)
             (let* (($local (gslt:supported $lang (Supply $support LNil)))
                    ($forms (gslt:dedup (gslt:tuple-list (collapse
                      (gslt:claim-form $view $mode $local $declared (gslt:choose-formation $items)))))))
               (case (gslt:bad-in $forms)
                 (((some $bad) $bad)
                  (none (Reading $support (gslt:reading-types $forms) (gslt:group-readings $finite
                           (gslt:dedup (gslt:reading-texts $forms)) $goal)))))))
            ($error $error)))))
      ($error $error))))
(= (gslt:write-claims $view $reader $lang $declared $sig LNil) (Ok LNil LNil LNil))
(= (gslt:write-claims $view $reader $lang $declared $sig (LCons $claim $rest))
   (let* (($req (gslt:request $reader $lang $sig ordinary LNil none $claim))
          ($result (case (gslt:bad-in $req)
            (((some $error) $error)
             (none (gslt:claim-forms $view $lang $declared $sig $req))))))
     (case (gslt:bad-in $result)
       (((some (gslt:bad $why $where)) (gslt:invalid $why $where))
        (none (let (Reading $support $seen $item) $result
           (case (gslt:write-claims $view $reader $lang $declared $sig $rest)
             (((Ok $types $roots $more)
               (Ok (gslt:append $support $types) (gslt:append $seen $roots) (LCons $item $more)))
              ($bad $bad)))))))))

; Only declarations requested by these observations need the extra
; entry points. A path and an outgoing query may change sorts.
(= (claim:features $mode $goal $tail)
   (case $goal
     (((compatible $inside) (claim:features compatible $inside (obligation:add compatible $tail)))
      ((at $sort $inside) (claim:features $mode $inside $tail))
      ((over $sorts $inside) (claim:features $mode $inside $tail))
      ((prove $_ "=" $_1) (obligation:add equality $tail))
      ((prove $_ "~>*" $_1)
       (obligation:add path (if (== $mode compatible) (obligation:add compatible-path $tail) $tail)))
      ((outgoing $_) (obligation:add path $tail))
      ((derivations $_) (obligation:add record-step $tail))
      ($other $tail))))
(= (claim:requests LNil) LNil)
(= (claim:requests (LCons $goal $goals))
   (claim:features ordinary $goal (claim:requests $goals)))
(= (claim:page (gvalue $items $exports $origins $collections $bare) $claims)
   (let $requests (claim:requests $claims)
     (gvalue (if (== $requests LNil) $items
               (LCons (gslt:new-item claims observation "requests" (Observation $requests)) $items))
             $exports $origins $collections $bare)))
(= (claim:program actions $lang $named $claims $support)
   (proved:compile $lang (claim:page $named $claims) $support))
(= (gslt:attach-claims $view $lang $named $source $claims)
   (case (gslt:pattern-reader)
     (((gslt:reader $parser)
       (let* (((gvalue $items $exports $origins $collections $bare) $named)
              ((JudgmentPresentation $js $is $fs) (gslt:judgment-presentation $items))
              ($decls (gslt:read-judgment-ports LNil (gslt:declaration-bodies $js)))
              ($sig (if (scheme:active $source) (some (scheme:signature $source)) none))
              ($result (gslt:write-claims $view (gslt:reader $parser) $lang $decls $sig $claims))
              ($closed (langdef:close-authored-parser $parser)))
         (case $result
           (((Ok $types $roots $all)
             (case (claim:program $view $lang $named $claims
                     (Supply (gslt:dedup $types) (gslt:dedup $roots)))
               (((Compiled $rules $frames $text) (Claims (Compiled $rules $frames $text) $all))
                ($bad $bad))))
            ($bad $bad)))))
      ($bad $bad))))

; Each observation runs separately against the same declarations.
(= (gslt:compile-claims $path $theory $library $claims)
   (claim:from-page actions $path $theory $library $claims))
(= (claim:from-page $view $path $theory $library $claims)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (claim:at-theory $view $name $value $blocks $claims))
      ($bad $bad))))

(= (gslt:compile-theory-claims $name $value $blocks $claims)
   (claim:at-theory actions $name $value $blocks $claims))
(= (claim:at-theory $view $name $value $blocks $claims)
   (case (gslt:program-presentation $name $value () $blocks)
     (((Presentation $lang $named)
       (let (gvalue $source $ex $os $cs $b) $value
         (gslt:attach-claims $view $lang $named $source (gslt:tuple-list $claims))))
      ($bad $bad))))

(= (gslt:compiled-goals $n $frames $text $goals)
   (let $goal (gslt:choose-formation $goals)
     (Compiled $n $frames (format-args "{}{}\n" ($text $goal)))))
(= (gslt:compile-claim $path $theory $library $claim)
   (claim:single actions $path $theory $library $claim))
(= (claim:single $view $path $theory $library $claim)
   (case (claim:from-page $view $path $theory $library ($claim))
     (((Claims (Compiled $n $frames $text) (LCons $group LNil))
       (case $group
         (((readings $goals) (gslt:compiled-goals $n $frames $text $goals))
          ((open-readings $goals)
           (superpose ((gslt:compiled-goals $n $frames $text $goals)
                       (gslt:pending "additional sorts can extend these readings" $claim))))
          ($goal (Compiled $n $frames (format-args "{}{}\n" ($text $goal)))))))
      ($bad $bad))))
