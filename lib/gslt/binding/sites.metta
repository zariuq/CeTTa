; Name resolution and capture inference use the same positions. A named
; site keeps the telescope. A spine needs only its depth.
(= (gslt:sites $side $names $path $p)
   (scope:locate (ByName $side $names) $path $p))
(= (gslt:spine-occurrences $side $path $depth $p)
   (scope:locate (ByDepth $side $depth) $path $p))
(= (gslt:invoked-names $p) (scope:locate Invoked LNil $p))
(= (scope:locate $view $path $p)
   (ast:fold-addressed scope:located scope:under scope:field scope:opaque (At $view $path ordinary) $p))

(= (scope:bind Invoked $kind $hint) Invoked)
(= (scope:bind (ByDepth $side $d) $kind $hint)
   (ByDepth $side (ast:depth-push $d $kind $hint)))
(= (scope:bind (ByName $side $ns) single $hint) (ByName $side (LCons $hint $ns)))
; The binder of a substitution has a value and no name.
(= (scope:bind (ByName $side $ns) subst none) (ByName $side (LCons written $ns)))
(= (scope:bind (ByName $side $ns) (multi $k) $hints)
   (let $slots (if (== (gslt:length $hints) $k) (gslt:reverse (gslt:somes $hints))
                  (gslt:replicate $k none LNil))
     (ByName $side (gslt:append $slots $ns))))
(= (scope:under (At $view $path $_role) $kind $hint)
   (At (scope:bind $view $kind $hint) (gslt:append $path (LCons 0 LNil)) ordinary))
(= (scope:field (At $view $path $_role) $parent $i)
   (At $view (gslt:append $path (LCons $i LNil))
       (if (and (== $i 0) (or (== $parent (operator invoke))
                              (and (== $parent (operator open-body)) (not (== $view Invoked))))) explicit ordinary)))

; Substitution opens a captured body. Only an explicit application
; introduces a function head. Both supply their own arguments.
(= (scope:use (At Invoked $path $role) $x)
   (if (== $role explicit) (LCons $x LNil) LNil))
(= (scope:use (At (ByName $side $names) $path $role) $x)
   (if (and (== $role explicit) (== $side support))
       (LCons (site $x explicit $path LNil) LNil)
       (if (and (not (== $role remainder)) (gslt:member (some $x) $names)) LNil
           (LCons (site $x $side $path $names) LNil))))
(= (scope:use (At (ByDepth $side $depth) $path $role) $x)
   (let $used (if (and (== $role explicit) (== $side implicit)) 0 $depth)
     (LCons (spine $x $side $path $used) LNil)))

(= (scope:opaque $_scope $_value) LNil)
(= (scope:located (At $view $path $role) $node)
   (case $node
     (((fvar $x) (scope:use (At $view $path $role) $x))
      ((apply $_op $xss) (ast:list-concat-onto $xss LNil))
      ((lambda $_hint $xs) $xs)
      ((mlambda $_k $_hints $xs) $xs)
      ((subst $body $value) (gslt:append $body $value))
      ((coll $_kind $xss none) (ast:list-concat-onto $xss LNil))
      ((coll $_kind $xss (some $name))
       (let $end (gslt:append $path (LCons (gslt:length $xss) LNil))
         (ast:list-concat-onto $xss (scope:use (At $view $end remainder) $name))))
      ($other LNil))))

(= (gslt:somes LNil) LNil)
(= (gslt:somes (LCons $n $ns)) (LCons (some $n) (gslt:somes $ns)))
(= (gslt:site-name (site $n $side $path $names)) $n)
(= (gslt:first-site $name LNil) none)
(= (gslt:first-site $name (LCons (site $n $side $path $names) $rest))
   (if (== $n $name) (some (site $n $side $path $names)) (gslt:first-site $name $rest)))
(= (gslt:site-names LNil) LNil)
(= (gslt:site-names (LCons $s $ss)) (LCons (gslt:site-name $s) (gslt:site-names $ss)))

; ---- the binders to which a variable is applied ----
; Each dependency is found by its name, or by position when unnamed.
(= (gslt:find-index $x LNil $i) none)
(= (gslt:find-index $x (LCons $y $ys) $i) (if (== $x $y) (some $i) (gslt:find-index $x $ys (+ $i 1))))
(= (gslt:argument-of $dependency $position $names)
   (let $positional (if (== (gslt:nth $names $position) (some none)) (some (bvar $position)) none)
     (case $dependency
       (((some $binder) (case (gslt:find-index (some $binder) $names 0) (((some $i) (some (bvar $i))) (none $positional))))
        ($_ $positional)))))
(= (gslt:arguments-from $deps $position $names)
   (case $deps
     ((LNil (some LNil))
      ((LCons $d $ds)
       (case (gslt:argument-of $d $position $names)
         (((some $a) (case (gslt:arguments-from $ds (+ $position 1) $names) (((some $as) (some (LCons $a $as))) (none none))))
          (none none)))))))
; An anonymous position shadows no name. In particular, eta-expanding
; a function of several arguments introduces consecutive unnamed slots.
(= (gslt:shadowed-label LNil) False)
(= (gslt:shadowed-label (LCons $label $rest))
   (case $label
     (((some $name) (or (gslt:member $label $rest) (gslt:shadowed-label $rest)))
      ($other (gslt:shadowed-label $rest)))))

; Every shared label stands at the same distance from the root.
(= (gslt:keeps-shared-labels LNil $names $i) True)
(= (gslt:keeps-shared-labels (LCons $d $ds) $names $i)
   (let $same (case $d
                (((some $name) (== (gslt:get-or (gslt:find-index $d $names 0) $i) $i))
                 ($other True)))
     (and $same (gslt:keeps-shared-labels $ds $names (+ $i 1)))))
(= (gslt:capture-spine $capture $depth)
   (gslt:capture-spine-from 0 $capture $depth))
(= (gslt:capture-spine-from $i $capture $depth)
   (if (< $i $capture) (LCons (bvar (+ (- $depth $capture) $i)) (gslt:capture-spine-from (+ $i 1) $capture $depth)) LNil))
; A slot without a name corresponds to the binder at the same distance
; from the root if every shared name stands at that distance as well.
; Otherwise the names decide, including permutations, and failing that
; the distance, provided that no name repeats.
(= (gslt:arguments-below $deps $names)
   (let* (($size (gslt:length $deps)) ($depth (gslt:length $names))
          ($aligned (if (<= $size $depth) (gslt:keeps-shared-labels $deps $names (- $depth $size)) False))
          ($nameless (or (gslt:member written $deps) (or (gslt:member none $deps) (gslt:member none $names)))))
     (if (if $aligned $nameless False)
         (some (gslt:capture-spine $size $depth))
         (case (gslt:arguments-from $deps 0 $names)
           (((some $args) (some $args))
            (none (if (if $aligned (not (or (gslt:shadowed-label $deps) (gslt:shadowed-label $names))) False)
                      (some (gslt:capture-spine $size $depth)) none)))))))
; If the nearest binders are those of substitutions, one for each
; dependency, then their values are the arguments. Otherwise the names
; decide, and the other dependencies take the values in their order.
(= (gslt:arguments-with-values $deps $names)
   (let $size (gslt:length $deps)
     (if (== (gslt:take $size $names) (gslt:replicate $size written LNil))
         (some (gslt:capture-spine $size $size))
         (gslt:named-or-valued $deps $names (gslt:value-positions 0 $names)))))
(= (gslt:value-positions $i LNil) LNil)
(= (gslt:value-positions $i (LCons $label $labels))
   (let $rest (gslt:value-positions (+ $i 1) $labels) (if (== $label written) (LCons $i $rest) $rest)))
(= (gslt:named-or-valued LNil $names $values) (some LNil))
(= (gslt:named-or-valued (LCons $d $ds) $names $values)
   (case (case $d (((some $name) (gslt:find-index $d $names 0)) ($_ none)))
     (((some $i) (gslt:argument-before $i (gslt:named-or-valued $ds $names $values)))
      (none (case $values
              (((LCons $i $more) (gslt:argument-before $i (gslt:named-or-valued $ds $names $more)))
               (LNil none)))))))
(= (gslt:argument-before $i none) none)
(= (gslt:argument-before $i (some $args)) (some (LCons (bvar $i) $args)))

; An explicit index consumes a place in the capture, innermost first.
; Resolve the surviving dependencies with the ordinary rules, then
; lift them under the new binder and put its argument at that place.
(= (place:remove-slot $i (LCons $d $ds))
   (if (== $i 0) $ds (LCons $d (place:remove-slot (- $i 1) $ds))))
(= (place:insert-bound $i LNil)
   (if (== $i 0) (LCons (bvar 0) LNil) LNil))
(= (place:insert-bound $i (LCons (bvar $j) $args))
   (let $shifted (LCons (bvar (+ 1 $j)) (place:insert-bound (- $i 1) $args))
     (if (== $i 0) (LCons (bvar 0) $shifted) $shifted)))
(= (gslt:arguments-at $mask $x $deps $names)
   (case $names
     (((LCons (some (place:selected $i)) $outer)
       ; A use of [v/#i]k cannot itself declare the capture of k.
       (if (case $deps (((LCons (some (place:selected $_)) $_rest) False)
                        ($_other (< $i (gslt:length $deps)))))
           (case (gslt:arguments-at $mask $x (place:remove-slot $i $deps) $outer)
             (((some $args) (some (place:insert-bound $i $args))) (none none)))
           none))
      ($_ (gslt:arguments-here $mask $x $deps $names)))))

; The arguments below these binders. The label value marks a binder that
; stands for the value of another variable. After an exclusion only names
; say which binder is which.
(= (gslt:arguments-here $mask $x $deps $names)
   (if (== $deps LNil) (some LNil)
     (let $excluded (place:constrained $x $mask)
       (if (or $excluded (gslt:member value $names))
           (let* (($all (place:unvalued (place:slots here LNil 0 $names)))
                  ($left (if $excluded (place:kept $mask $x $all) $all)))
             (case (gslt:arguments-among $excluded $deps (place:labels $left))
               (((some $args) (some (place:positions $left $args))) (none none))))
           (gslt:arguments-among False $deps $names)))))
(= (gslt:arguments-among $by-name $deps $names)
   (if (gslt:member written $names) (gslt:arguments-with-values $deps $names)
       (if $by-name (gslt:arguments-from $deps 0 $names) (gslt:arguments-below $deps $names))))

; ---- the binders on which a variable of a rule depends ----
; A variable depends on the binders around it, at either end of the rule
; and in the answers of its premises. It can stand below different
; binders. Then the shallowest of its places decides, and the first one
; of several. The source of a premise asks a question. It opens no
; variable and only counts for one that has another place. Of two places
; below equally many binders, one where each of them has a sort of its
; own is better than one below the binder of a substitution.
; A slot keeps the spelling of its binder and where that binder stands:
; a pattern of the rule, the path to a place below it, and its position
; among the binders there. These patterns are the two sides, the ends
; and arguments of a call, and the binders that a call itself opens.
(= (place:slots $key $path $i LNil) LNil)
(= (place:slots $key $path $i (LCons $label $labels))
   (LCons (place:slot $label (place:origin $key $path $i)) (place:slots $key $path (+ $i 1) $labels)))
(= (place:own-slots $k $binders)
   (place:slots (place:own $k) LNil 0 (gslt:replicate (gslt:length $binders) none LNil)))
; The label (some (place:written LABEL)) says that LABEL is the name of a
; binder which gets a value. It counts as that name.
(= (place:labels LNil) LNil)
(= (place:labels (LCons (place:slot $label $_) $slots)) (LCons (place:name-of $label) (place:labels $slots)))
(= (place:name-of $label) (case $label (((some (place:written $name)) $name) ($_ $label))))

; The places in a pattern below the binders of a scope. A name spelled
; like one of these binders has none. An explicitly applied variable has
; its arguments, so it stands at the root whatever encloses it.
(= (place:pattern $role $key $scope $p)
   (let $around (place:labels $scope)
     (place:sites $role $key $scope (gslt:length $around) (gslt:sites support $around LNil $p))))
(= (place:sites $role $key $scope $around LNil) LNil)
(= (place:sites $role $key $scope $around (LCons (site $x $kind $path $labels) $sites))
   (LCons (place:at $x
            (if (== $kind explicit) LNil
                (gslt:append (place:slots $key $path 0 (gslt:take (- (gslt:length $labels) $around) $labels)) $scope))
            $role)
     (place:sites $role $key $scope $around $sites)))
(= (place:arguments $k $scope $i LNil) LNil)
(= (place:arguments $k $scope $i (LCons $arg $args))
   (gslt:append (place:pattern answer (place:argument $k $i) $scope $arg) (place:arguments $k $scope (+ $i 1) $args)))

; What the premises say about places, in their written order. Each is
; addressed by its position among the calls. An exclusion is no call.
(= (place:part $k $premise)
   (case $premise
     (((query $_ $args) (place:reads $k $args))
      ((step $s $t) (place:moves $k LNil $s $t))
      ((path $s $t) (place:moves $k LNil $s $t))
      ((scoped $binders $_ $s $t) (place:moves $k (place:own-slots $k $binders) $s $t))
      ((scoped-path $binders $_ $_2 $s $t) (place:moves $k (place:own-slots $k $binders) $s $t))
      ((fresh (lit-symbol $_) $_2) (place:reads $k LNil))
      ((fresh $x $_) (place:tests $x))
      ((allof $collection $member $body) (place:members $collection $member (place:part $k $body)))
      ($_ (place:reads $k LNil)))))
(= (place:parts $calls LNil) LNil)
(= (place:parts $calls (LCons $premise $premises))
   (let $rest (place:parts $calls $premises)
     (case (gslt:index-of $premise $calls 0)
       (((some $k) (LCons (place:part $k $premise) $rest)) (none $rest)))))

; An exclusion x # t takes a binder x away from the variables of t. The
; binders of t itself supply the outer slots, so it concerns the others.
(= (place:excluded $name $label $i LNil) False)
(= (place:excluded $name $label $i (LCons (place:exclusion $x $binder $depth) $rest))
   (or (and (== $name $x) (and (== $label $binder) (<= $depth $i))) (place:excluded $name $label $i $rest)))
(= (place:kept $mask $x LNil) LNil)
(= (place:kept $mask $x (LCons (place:slot $label $origin) $slots))
   (let $rest (place:kept $mask $x $slots)
     (if (place:excluded $x (place:name-of $label) (gslt:length $slots) $mask) $rest (LCons (place:slot $label $origin) $rest))))
(= (place:decisive $mask $x $places) (place:shallowest $mask $x none $places))
(= (place:shallowest $mask $x $best LNil) $best)
(= (place:shallowest $mask $x $best (LCons (place:at $y $slots $_) $places))
   (place:shallowest $mask $x
     (if (== $x $y)
         (let $here (if (== $mask LNil) $slots (place:kept $mask $x $slots))
           (case $best (((some $known) (if (place:better $here $known) (some $here) $best))
                        (none (some $here)))))
         $best)
     $places))
(= (place:better $here $known)
   (let* (($size (gslt:length $here)) ($least (gslt:length $known)))
     (if (== $size $least) (if (place:below-value $known) (not (place:below-value $here)) False)
         (< $size $least))))
(= (place:below-value LNil) False)
(= (place:below-value (LCons (place:slot $label $_) $slots))
   (case $label ((written True) ((some (place:written $_2)) True) ($_3 (place:below-value $slots)))))

; A step on a variable runs below the binders around that variable, and
; a test of all members below those around the collection, unless it
; already stands in a scope.
(= (place:body $scope $s)
   (if (== $scope LNil) (case $s (((fvar $x) (some $x)) ($_ none))) none))
(= (place:around $mask $seen $scope $s)
   (case (place:body $scope $s)
     (((some $x) (gslt:get-or (place:decisive $mask $x $seen) LNil))
      (none $scope))))
(= (place:within $mask $seen $scope $part)
   (case $part
     (((place:reads $k $args) (place:arguments $k $scope 0 $args))
      ((place:tests $x) (LCons (place:at $x LNil answer) LNil))
      ((place:moves $k $own $s $t)
       (let $inside (gslt:append $own $scope)
         (case (place:body $inside $s)
           (((some $x)
             (case (place:decisive $mask $x $seen)
               ((none LNil) ((some $slots) (place:pattern answer (place:end $k to) $slots $t)))))
            (none (gslt:append (place:pattern source (place:end $k from) $inside $s)
                               (place:pattern answer (place:end $k to) $inside $t)))))))
      ((place:members $collection $member $body)
       (if (== $scope LNil)
           (case (place:decisive $mask $collection $seen)
             ((none LNil) ((some $slots) (place:inside $mask $seen $slots $member $body))))
           (LCons (place:at $collection $scope source) (place:inside $mask $seen $scope $member $body)))))))
(= (place:inside $mask $seen $scope $member $body)
   (place:without $member (place:within $mask (place:entered $member $scope $seen) $scope $body)))
(= (place:entered $member $slots $seen) (LCons (place:at $member $slots answer) (place:without $member $seen)))
(= (place:without $x LNil) LNil)
(= (place:without $x (LCons (place:at $y $slots $role) $places))
   (let $rest (place:without $x $places)
     (if (== $x $y) $rest (LCons (place:at $y $slots $role) $rest))))
(= (place:known $x LNil) False)
(= (place:known $x (LCons (place:at $y $_ $_2) $places)) (if (== $x $y) True (place:known $x $places)))
(= (place:opened $seen LNil) LNil)
(= (place:opened $seen (LCons (place:at $x $slots $role) $places))
   (let $rest (place:opened $seen $places)
     (if (if (== $role answer) True (place:known $x $seen)) (LCons (place:at $x $slots $role) $rest) $rest)))
(= (place:derived $mask $seen LNil) LNil)
(= (place:derived $mask $seen (LCons $part $parts))
   (gslt:append (place:opened $seen (place:within $mask $seen LNil $part)) (place:derived $mask $seen $parts)))
(= (place:spread $mask $seen $parts)
   (let $next (gslt:dedup (gslt:append $seen (place:derived $mask $seen $parts)))
     (if (== $next $seen) $seen (place:spread $mask $next $parts))))

; A subject without a place stands at the root, first one that no premise
; answers. Subjects that wait for each other start there together.
(= (place:subjects LNil) LNil)
(= (place:subjects (LCons $part $parts)) (gslt:append (place:subject $part) (place:subjects $parts)))
(= (place:subject $part)
   (case $part
     (((place:moves $_ LNil (fvar $x) $_2) (LCons $x LNil))
      ((place:members $collection $member $body) (LCons $collection (gslt:drop-name $member (place:subject $body))))
      ($_ LNil))))
(= (place:missing $seen LNil) LNil)
(= (place:missing $seen (LCons $x $xs))
   (let $rest (place:missing $seen $xs) (if (place:known $x $seen) $rest (LCons $x $rest))))
(= (place:roots LNil) LNil)
(= (place:roots (LCons $x $xs)) (LCons (place:at $x LNil answer) (place:roots $xs)))
(= (place:answers LNil) LNil)
(= (place:answers (LCons (place:at $x $slots $role) $places))
   (let $rest (place:answers $places) (if (== $role answer) (LCons (place:at $x $slots $role) $rest) $rest)))
(= (place:settled $mask $subjects $parts $known)
   (let* (($seen (place:spread $mask $known $parts)) ($late (place:missing $seen $subjects)))
     (if (== $late LNil) $seen
         (let* (($open (place:spread $mask (gslt:append $known (place:roots $late)) $parts))
                ($alone (place:missing (place:answers (place:derived $mask $open $parts)) $late)))
           (place:settled $mask $subjects $parts
             (gslt:append $known (place:roots (if (== $alone LNil) $late $alone))))))))
(= (place:all $mask $lhs $rhs $parts)
   (let $sides (gslt:append (place:pattern answer (place:side left) LNil $lhs) (place:pattern answer (place:side right) LNil $rhs))
     (if (== $parts LNil) $sides
         (place:settled $mask (gslt:dedup (place:subjects $parts)) $parts
           (gslt:append $sides (place:derived $mask LNil $parts))))))

; An exclusion counts for a variable if one of its places loses a binder.
; Then only names say which binder is which, at all of its places.
(= (place:reduced $mask $x LNil) False)
(= (place:reduced $mask $x (LCons (place:at $y $slots $_) $places))
   (if (if (== $x $y) (not (== (place:kept $mask $x $slots) $slots)) False) True (place:reduced $mask $x $places)))
(= (place:active $mask $seen LNil) LNil)
(= (place:active $mask $seen (LCons (place:exclusion $x $label $depth) $rest))
   (let $more (place:active $mask $seen $rest)
     (if (place:reduced $mask $x $seen) (LCons (place:exclusion $x $label $depth) $more) $more)))

(= (place:constrained $x LNil) False)
(= (place:constrained $x (LCons (place:exclusion $y $_ $_2) $rest))
   (if (== $x $y) True (place:constrained $x $rest)))
; An application lists positions among the binders that are left. These
; are the positions among all binders.
(= (place:unvalued LNil) LNil)
(= (place:unvalued (LCons (place:slot $label $origin) $slots))
   (let $rest (place:unvalued $slots) (if (== $label value) $rest (LCons (place:slot $label $origin) $rest))))
(= (place:positions $slots LNil) LNil)
(= (place:positions $slots (LCons (bvar $i) $args))
   (let (some (place:slot $_ (place:origin $_2 $_3 $at))) (gslt:nth $slots $i)
     (LCons (bvar $at) (place:positions $slots $args))))

; ---- names of binders in premises ----
; A step on a body and a test of its members run below the binders around
; the body. An undeclared name there can be one of these binders. A
; declared name is always the parameter, and a member hides a binder.
; Edit the patterns of a premise, each with the binders around it.
(= (place:edited $edit $mask $seen $scope $premise)
   (case $premise
     (((step $s $t)
       (let $at (place:around $mask $seen $scope $s) (step (place:edit $edit $at $s) (place:edit $edit $at $t))))
      ((path $s $t)
       (let $at (place:around $mask $seen $scope $s) (path (place:edit $edit $at $s) (place:edit $edit $at $t))))
      ((query $r $args) (query $r (place:edit-each $edit $scope $args)))
      ((scoped $binders $type $s $t)
       (let $at (gslt:append (place:own-slots 0 $binders) $scope)
         (scoped $binders $type (place:edit $edit $at $s) (place:edit $edit $at $t))))
      ((scoped-path $binders $from $to $s $t)
       (let $at (gslt:append (place:own-slots 0 $binders) $scope)
         (scoped-path $binders $from $to (place:edit $edit $at $s) (place:edit $edit $at $t))))
      ((fresh $x $t) (fresh (place:edit-name $edit $scope $x) (place:edit-subject $edit $scope $t)))
      ((allof $collection $member $body)
       (let $at (place:around $mask $seen $scope (fvar $collection))
         (allof $collection $member
           (place:edited (place:hiding $member $edit) $mask (place:entered $member $at $seen) $at $body))))
      ($other $other))))
(= (place:edit-each $edit $scope LNil) LNil)
(= (place:edit-each $edit $scope (LCons $p $ps))
   (LCons (place:edit $edit $scope $p) (place:edit-each $edit $scope $ps)))
(= (place:hiding $member $edit)
   (case $edit
     (((place:mark $declared) (place:mark (LCons $member $declared)))
      ((place:apply (place:reading $mask $seen $active) $open)
       (place:apply (place:reading $mask (place:without $member $seen) $active) $open))
      ($_ $edit))))
(= (place:edit-name $edit $scope $x)
   (case $edit
     (((place:apply $_ $_2) $x)
      ($_3 (case (place:edit $edit $scope (if (== (get-metatype $x) Expression) $x (fvar $x)))
             (((fvar $name) $name) ($binder $binder)))))))
(= (place:edit $edit $scope $p)
   (case $edit
     (((place:apply $_ $_2)
       (ast:fold-addressed place:applied scope:under scope:field place:same
         (At (ByName $edit (place:written-labels $scope)) LNil ordinary) $p))
      ($_3 (if (== $scope LNil) $p (place:edit-binders $edit $scope $p))))))
(= (place:edit-binders $edit $scope $p)
   (case $edit
     (((place:mark $declared)
       (let $names (place:open-names $declared $scope)
         (if (== $names LNil) $p (ast:fold-extended place:marked place:shadow place:same $names $p))))
      ($_ (ast:fold-extended place:found place:deeper place:same ($edit $scope 0) $p)))))
(= (place:edited-all $edit $mask $seen LNil) LNil)
(= (place:edited-all $edit $mask $seen (LCons $p $ps))
   (LCons (place:edited $edit $mask $seen LNil $p) (place:edited-all $edit $mask $seen $ps)))
(= (place:same $_ $node) $node)
(= (place:open-names $declared LNil) LNil)
(= (place:open-names $declared (LCons (place:slot $label $_) $slots))
   (let $names (place:open-names $declared $slots)
     (case $label
       (((some $w) (if (or (gslt:member $w $declared) (gslt:member $w $names)) $names (LCons $w $names)))
        ($_2 $names)))))

; While a theory is loaded, (lit-symbol "w") marks the nearest binder w
; around the premise. It stays a name, so the premise can move with its
; rule to another theory.
(= (place:marked $names $node)
   (case $node (((fvar $x) (if (gslt:member $x $names) (lit-symbol $x) $node)) ($_ $node))))
(= (place:shadow $names $kind $hint)
   (case $kind
     ((single (case $hint (((some $w) (gslt:drop-name $w $names)) ($_ $names))))
      ((multi $_2) (gslt:filter-out $names $hint))
      ($_3 $names))))
(= (place:marked-names $t)
   (case $t
     (((lit-symbol $w) (LCons $w LNil))
      ($_ (if (== (get-metatype $t) Expression) (place:marked-in-items $t) LNil)))))
(: place:marked-in-items (-> Atom %Undefined%))
(= (place:marked-in-items $t)
   (if (== (size-atom $t) 0) LNil
       (let ($h $rest) (decons-atom $t)
         (gslt:append (place:marked-names $h) (place:marked-in-items $rest)))))

; The compiler replaces the name by the distance of the binder from the
; root of the scope. It is the same below all binders of a pattern. The
; sort comes from the pattern where the binder stands, if that shows it.
(= (place:found ($edit $scope $depth) $node)
   (case $node
     (((lit-symbol $w)
       (case (gslt:index-of (some $w) (place:labels $scope) 0)
         (((some $i)
           (let (some (place:slot $_ $origin)) (gslt:nth $scope $i)
             (case $edit
               (((place:sorted $sorts)
                 (lit-symbol (place:level (- (gslt:length $scope) $i)
                               (gslt:get-or (gslt:lookup-type $sorts $origin) unsorted))))
                (nameless (bvar (+ $depth $i)))))))
          (none (gslt:bad "a premise names a binder that is not around it" $w)))))
      ($_2 $node))))
(= (place:deeper ($edit $scope $depth) $kind $hint) ($edit $scope (ast:depth-push $depth $kind $hint)))
(= (place:level-index $level $scope) (- (gslt:length $scope) $level))

; A reader of terms without names takes the index of the binder, counted
; from the place in the premise.
(= (place:indexed $context $lhs $rhs $ps)
   (if (== (place:marked-names $ps) LNil) $ps
       (case (place:exclusions (gslt:context-names $context) $lhs $rhs $ps)
         (((Conditions $calls $mask)
           (place:edited-all nameless $mask (place:all $mask $lhs $rhs (place:parts $calls $ps)) $ps))
          ($bad $bad)))))

; A freshness test has one name. A declared one is a parameter of the
; rule. Any other can name a binder around a variable of the subject.
; Then the test only takes that binder away and is no call.
(= (place:binds $x $label $depth LNil) False)
(= (place:binds $x $label $depth (LCons (place:at $y $slots $_) $places))
   (if (if (== $x $y) (gslt:member $label (gslt:take (- (gslt:length $slots) $depth) (place:labels $slots))) False)
       True (place:binds $x $label $depth $places)))
(= (place:exposed $label $places LNil) LNil)
(= (place:exposed $label $places (LCons (site $x $kind $_ $own) $sites))
   (let* (($rest (place:exposed $label $places $sites)) ($depth (gslt:length $own)))
     (if (if (== $kind explicit) False (place:binds $x $label $depth $places))
         (LCons (place:exclusion $x $label $depth) $rest) $rest)))
(= (place:undeclared-test $formals LNil) False)
(= (place:undeclared-test $formals (LCons $premise $rest))
   (case $premise
     (((fresh $x $_) (if (gslt:member $x $formals) (place:undeclared-test $formals $rest) True))
      ($_2 (place:undeclared-test $formals $rest)))))
(= (place:exclusions $formals $lhs $rhs $ps)
   (if (place:undeclared-test $formals $ps)
       (place:divided $formals (place:all LNil $lhs $rhs (place:parts $ps $ps)) $ps)
       (Conditions $ps LNil)))
(= (place:divided $formals $places LNil) (Conditions LNil LNil))
(= (place:divided $formals $places (LCons $premise $rest))
   (case (place:divided $formals $places $rest)
     (((Conditions $calls $mask)
       (case (place:taken $formals $places $premise)
         ((LNil (Conditions (LCons $premise $calls) $mask))
          ($slots
           (let (fresh $name $subject) $premise
             (if (gslt:member $name (gslt:names $subject))
                 (gslt:bad "a local freshness subject contains the name required to be absent" $name)
                 (Conditions $calls (gslt:append $slots $mask))))))))
      ($bad $bad))))
(= (place:taken $formals $places $premise)
   (case $premise
     (((fresh $x $t)
       (if (gslt:member $x $formals) LNil (place:exposed (some $x) $places (gslt:sites support LNil LNil $t))))
      ($_ LNil))))

; ---- values for binders ----
; (subst ^x.p a) is p with a for x. The substitution has no name for its
; binder any more, but a variable below it can need the name to find its
; arguments. So every variable is read with the names and without them.
; Where the two differ, it gets its arguments from substitutions of its
; own, whose binders stand nearest to it.
(= (place:mark-values $p) (ast:fold-extended place:mark-application ast:const-push place:same () $p))
(= (place:mark-application $_ $node)
   (case $node
     ; Resolution may turn a bare spelling into a nullary constructor.
     ; Such a term has no captured outer dependency to select.
     (((lambda (some (place:selected $i)) (apply $head LNil))
       (if (== $i 0) $node (gslt:bad "a nonzero substitution index requires a captured body" $i)))
      ((apply $role (LCons $function $operands))
       (if (or (== $role invoke) (== $role open-body))
           (apply $role (LCons (place:mark-binders (gslt:length $operands) $function) $operands))
           $node))
      ($_2 $node))))
(= (place:mark-binders $count $function)
   (if (== $count 0) $function
     (case $function
       (((lambda (some (place:written $name)) $body)
         (lambda (some (place:written $name)) (place:mark-binders $count $body)))
        ((lambda $name $body) (lambda (some (place:written $name)) (place:mark-binders (- $count 1) $body)))
        ((mlambda $size LNil $body)
         (mlambda $size LNil (place:mark-binders (if (> $count $size) (- $count $size) 0) $body)))
        ((mlambda $size $names $body)
         (let ($marked $left) (place:mark-names $count $names)
           (mlambda $size $marked (place:mark-binders $left $body))))
        ((apply $role (LCons $inner $operands))
         (if (or (== $role invoke) (== $role open-body))
             (apply $role (LCons (place:mark-binders $count $inner) $operands)) $function))
        ($_ $function)))))
; The names with a mark, and the number of values that are left. An inner
; application has marked the binders of its own values.
(= (place:mark-names $count LNil) (LNil $count))
(= (place:mark-names $count (LCons $name $names))
   (case $name
     (((place:written $_)
       (let ($marked $left) (place:mark-names $count $names) ((LCons $name $marked) $left)))
      ($_2
       (if (== $count 0) ((LCons $name $names) 0)
           (let ($marked $left) (place:mark-names (- $count 1) $names)
             ((LCons (place:written (some $name)) $marked) $left)))))))

(= (place:reading-of (Conditions $calls $mask) $lhs $rhs $ps)
   (let $seen (place:all $mask $lhs $rhs (place:parts $calls $ps))
     (place:reading $mask $seen (place:active $mask $seen $mask))))
; Both are the same rule. In the first one the binders with a value are
; marked, and in the second one they are gone. An exclusion cannot take
; away a binder that is gone, so both have the same exclusions.
(= (place:with-values $marked $open)
   (case ($marked $open)
     (((($kind $n $c $ps $l $r none) ($_ $_2 $_3 $ps2 $l2 $r2 $_4))
       (let $formals (gslt:context-names $c)
         (case ((place:exclusions $formals $l $r $ps) (place:exclusions $formals $l2 $r2 $ps2))
           ((((Conditions $calls $mask) (Conditions $calls2 $mask2))
             (if (== $mask $mask2)
                 (let* (((place:reading $_5 $seen $active) (place:reading-of (Conditions $calls $mask) $l $r $ps))
                        ($edit (place:apply (place:reading $mask $seen $active)
                                 (place:reading-of (Conditions $calls2 $mask2) $l2 $r2 $ps2))))
                   ($kind $n $c (place:edited-all $edit $mask $seen $ps)
                     (place:edit $edit LNil $l) (place:edit $edit LNil $r) none))
                 (gslt:bad "a freshness test names the binder of a substitution" $n)))
            ($_6 $marked)))))
      ($_7 $marked))))

; A test can use a variable below fewer binders than the variable has, and
; then it opens the others. Only names say which of them have values, so
; the substitutions of such a subject stay applications of named binders.
(= (place:edit-subject $edit $scope $t)
   (case $edit
     (((place:apply $named $open)
       (if (place:lacks-argument $named (gslt:sites support (place:written-labels $scope) LNil $t))
           (place:kept (ast:fold-extended place:unmarked ast:const-push place:same () $t))
           (place:edit $edit $scope $t)))
      ($_ (place:edit $edit $scope $t)))))
(= (place:lacks-argument $named LNil) False)
(= (place:lacks-argument $named (LCons (site $x $kind $_ $labels) $sites))
   (if (if (== $kind explicit) False (== (place:arguments-by $named $x (place:label-names $labels)) none))
       True (place:lacks-argument $named $sites)))
(= (place:unmarked $_ $node)
   (case $node
     (((lambda (some (place:written $name)) $body) (lambda $name $body))
      ((mlambda $size $names $body) (place:unmarked-block $size $names $body))
      ((apply open-body $fields) (apply invoke $fields))
      ($_2 $node))))

; Each value has a binder of its own, and the others stay a block.
(= (place:unmarked-block $size $names $body)
   (case $names
     (((LCons (place:written $name) $rest) (lambda $name (place:unmarked-block (- $size 1) $rest $body)))
      ($_ (if (== $size 0) $body (mlambda $size $names $body))))))

(= (place:written-labels LNil) LNil)
(= (place:written-labels (LCons (place:slot $label $_) $slots)) (LCons $label (place:written-labels $slots)))
(= (place:label-names LNil) LNil)
(= (place:label-names (LCons $label $labels)) (LCons (place:name-of $label) (place:label-names $labels)))
(= (place:label-values LNil) LNil)
(= (place:label-values (LCons $label $labels))
   (LCons (case $label (((some (place:written $_)) written) ($_2 $label))) (place:label-values $labels)))
(= (place:applied (At (ByName (place:apply $named $open) $labels) $path $role) $node)
   (case $node
     (((fvar $x)
       (if (or (== $role explicit) (gslt:member (some $x) (place:label-names $labels))) $node
           (place:with-arguments $named $open $labels $x)))
      ((coll $kind $items (some $x))
       (if (== (place:with-arguments $named $open $labels $x) (fvar $x)) $node
           (gslt:bad "a substitution moves the binders of a collection variable" $x)))
      ($_ $node))))
(= (place:with-arguments $named $open $labels $x)
   (let $args (place:arguments-by $named $x (place:label-names $labels))
     (if (== $args (place:arguments-by $open $x (place:label-values $labels))) (fvar $x)
         (case $args
           (((some $terms) (place:through $terms (fvar $x)))
            (none (gslt:bad "the binders around a variable do not supply its arguments" $x)))))))
(= (place:arguments-by (place:reading $mask $seen $active) $x $names)
   (case (place:decisive $mask $x $seen)
     (((some $slots) (gslt:arguments-at $active $x (place:labels $slots) $names)) (none (some LNil)))))
(= (place:through LNil $p) $p)
(= (place:through (LCons (bvar $i) $args) $p)
   (place:through $args (subst $p (bvar (+ $i (gslt:length $args))))))

; ---- names at loading ----
; The finished patterns decide which binder a premise can name, and a
; binder hides a constant with its spelling. Most rules name none, so
; look for a common spelling first.
(= (place:binder-names LNil) LNil)
(= (place:binder-names (LCons $p $rest)) (gslt:append (place:hints $p) (place:binder-names $rest)))
(= (place:hints $p) (ast:fold-extended place:hint ast:const-push place:hint () $p))
(= (place:hint $_ $node)
   (case $node
     (((lambda (some $w) $names) (LCons $w $names))
      ((lambda none $names) $names)
      ((mlambda $_2 $ws $names) (gslt:append $ws $names))
      ((apply $_3 $lists) (ast:list-concat-onto $lists LNil))
      ((coll $_4 $lists $_5) (ast:list-concat-onto $lists LNil))
      ((subst $names $more) (gslt:append $names $more))
      ($_6 LNil))))
(= (place:patterns LNil) LNil)
(= (place:patterns (LCons $premise $rest))
   (let $more (place:patterns $rest)
     (case $premise
       (((step $s $t) (LCons $s (LCons $t $more)))
        ((path $s $t) (LCons $s (LCons $t $more)))
        ((scoped $_ $_2 $s $t) (LCons $s (LCons $t $more)))
        ((scoped-path $_ $_2 $_3 $s $t) (LCons $s (LCons $t $more)))
        ((query $_ $args) (gslt:append $args $more))
        ((allof $_ $_2 $body) (gslt:append (place:patterns (LCons $body LNil)) $more))
        ($_ $more)))))
(= (place:names-binders $formals $lhs $rhs $ps)
   (let $open (gslt:undeclared (gslt:names-of-premises $ps) $formals)
     (if (== $open LNil) False
         (gslt:any-member $open (place:binder-names (LCons $lhs (LCons $rhs (place:patterns $ps))))))))

(= (place:resolved $ls $formals $lhs $rhs $ps)
   (let $known (place:constants $ls $formals $ps)
     (if (place:names-binders $formals $lhs $rhs $ps)
         (case (place:exclusions $formals $lhs $rhs $known)
           (((Conditions $calls $mask)
             (place:resolve-each $ls $formals $mask
               (place:all $mask $lhs $rhs (place:parts $calls $known)) $calls $known $ps))
            ($_ $known)))
         $known)))
(= (place:constants $ls $formals LNil) LNil)
(= (place:constants $ls $formals (LCons $p $ps))
   (LCons (gslt:resolve-premise $ls $formals $p) (place:constants $ls $formals $ps)))
; The name that an exclusion takes away is no constant in its subject.
(= (place:resolve-each $ls $formals $mask $seen $calls LNil LNil) LNil)
(= (place:resolve-each $ls $formals $mask $seen $calls (LCons $known $others) (LCons $p $ps))
   (LCons (if (gslt:member $known $calls)
              (gslt:resolve-premise $ls $formals (place:edited (place:mark $formals) $mask $seen LNil $p))
              (let (fresh $x $_) $p (gslt:resolve-premise $ls (LCons $x $formals) $p)))
     (place:resolve-each $ls $formals $mask $seen $calls $others $ps)))

(= (gslt:resolve-decl $ls $decl)
   (case $decl
     ((($kind $n $c $ps $l $r $b)
       (let* (($formals (gslt:context-names $c)) ($left (gslt:resolve $ls $formals $l)) ($right (gslt:resolve $ls $formals $r)))
         ($kind $n $c (place:resolved $ls $formals $left $right $ps) $left $right $b)))
      ($other $other))))
(= (gslt:resolve-decls $ls LNil) LNil)
(= (gslt:resolve-decls $ls (LCons $r $rs)) (LCons (gslt:resolve-decl $ls $r) (gslt:resolve-decls $ls $rs)))
