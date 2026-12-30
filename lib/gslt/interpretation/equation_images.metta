; A declared equation is carried by a checked proof at its schematic
; operands. The receiving proof can use any number of primitive equations.

(= (gslt:equation-images $mode $map (language $name $types $terms $equations $rules) $formations $target $program $comparison $profile)
   (gslt:equation-image-list $mode $map (SourceReading (language $name $types $terms $equations $rules) $formations)
     $target $program $comparison $equations $profile))

; A splice is a variable ranging over collections. Its declaration
; needs a proof with that variable in scope, just as a premise does.
(= (gslt:object-boundary $premises $lhs $rhs)
   (and (== $premises LNil) (== (gslt:rest-names-list (LCons $lhs (LCons $rhs LNil))) LNil)))

(= (gslt:equation-image-list $mode $map $source $target $program $comparison LNil $profile) (Ok LNil))
(= (gslt:equation-image-list $mode $map $source $target $program $comparison
     (LCons (equation $label $types $premises $lhs $rhs $binding) $rest) $profile)
   (let $images (gslt:guarded-declaration-image $mode $map $source $target $program $comparison equation-premises $profile
                     $label (dequation (equation $label $types $premises $lhs $rhs $binding)))
     (case $images
       (((Ok $found)
         (case (gslt:equation-image-list $mode $map $source $target $program $comparison $rest $profile)
           (((Ok $tail) (Ok (gslt:append $found $tail))) ($other $other))))
        ($other $other)))))

(= (gslt:guarded-declaration-text $target $candidate $declaration)
   (classes:line "" (gslt:interp-empty) (SourceReading $target LNil) $candidate $declaration))

(= (gslt:premise-grade $premise)
   (case $premise
     (((step $s $t) step)
      ((scoped $bs $type $s $t) step)
      ((path $s $t) path)
      ((scoped-path $bs $a $b $s $t) path)
      ((allof $coll $x $body) (each (gslt:premise-grade $body)))
      ($other exact))))

; Read the target and the mapped declarations together, so class numbers
; are local to one comparison. Only receiving declarations may justify
; an image. A temporary declaration can ask a question, never answer it.
(= (classes:receivers $prefix LNil) LNil)
(= (classes:receivers $prefix (LCons ($label $id) $rest))
   (let $tail (classes:receivers $prefix $rest)
     (if (str:starts-with $label $prefix) $tail
         (LCons ((repr $id) $label) $tail))))

(= (classes:index $prefix $text)
   (case (tcalc:rule-classes $text)
     (((RuleClasses $rows)
       (let $pairs (gslt:tuple-list $rows)
         (ClassIndex (gslt:str-map-build $pairs)
                     (gslt:str-map-build (classes:receivers $prefix $pairs)))))
      ($other none))))

; A declaration can have several typed readings. Prefer a single
; receiving label to carry all of them. Prefer its original name.
(= (classes:cover $index $wanted LNil) none)
(= (classes:cover $index $wanted (LCons $name $rest))
   (if (gslt:all-member $wanted (gslt:str-map-get $index $name))
       (some $name)
       (classes:cover $index $wanted $rest)))

(= (classes:select (ClassIndex $labels $receivers) $name $candidate)
   (case (gslt:str-map-get $labels $candidate)
     ((LNil none)
      ((LCons $first $rest)
       (let* (($choices (gslt:str-map-get $receivers (repr $first)))
              ($order (if (gslt:member $name $choices) (LCons $name $choices) $choices)))
         (classes:cover $labels (LCons $first $rest) $order))))))

; Both orientations of an equation belong to the same instance.
(= (classes:sites $labels $receivers $tag LNil) (some LNil))
(= (classes:sites $labels $receivers $tag (LCons $id $rest))
   (let* (((Pair $wanted $more) (if (== $tag drewrite) (Pair (LCons $id LNil) $rest)
                                  (let (LCons $back $later) $rest
                                    (Pair (LCons $id (LCons $back LNil)) $later))))
          ($names (gslt:str-map-get $receivers (repr $id))))
     (case (classes:cover $labels $wanted $names)
       (((some $receiver)
         (case (classes:sites $labels $receivers $tag $more)
           (((some $tail) (some (LCons $receiver $tail))) (none none))))
        (none none)))))

(= (classes:family (ClassIndex $labels $receivers) $name $candidate $tag)
   (case (classes:select (ClassIndex $labels $receivers) $name $candidate)
     ((none
       (case (gslt:str-map-get $labels $candidate)
         ((LNil none)
          ($ids (case (classes:sites $labels $receivers $tag $ids)
                  (((some $sites) (some (ByReading $sites))) (none none)))))))
      ($found $found))))

(= (classes:key $prefix $tag $name)
   (str:concat (str:concat $prefix (if (== $tag drewrite) "R" "E")) $name))

; Read the entire scope at once. In particular A in the formal parameter
; and A inside HashBag(A) are the same local. For class comparison keep
; Transform locals as symbols. For derivability use the typed open terms.
(= (classes:locals LNil) ())
(= (classes:locals (LCons (token $name) $rest))
   (gslt:prepend-field (str:string->symbol $name) (classes:locals $rest)))

; The parameters of a rule come from its context. A variable of one
; member stands only in the premises.
(= (classes:variables LNil) LNil)
(= (classes:variables (LCons $part $rest))
   (gslt:append
     (case $part
       (((token $text) (if (str:starts-with $text "$") (LCons $part LNil) LNil))
        ((form $parts) (classes:variables $parts))
        ($_ LNil)))
     (classes:variables $rest)))
(= (classes:operands $mode (OpenRule $sort $lhs $rhs $goals
      (rewrite $label $context $premises $left $right $binding)))
   (let* (($schema (rewrite $label $context $premises $left $right $binding))
          ((Pair $parameters $objects) (gslt:rigid-formals $schema (gslt:rigid-environment $context) $context))
          ($own (gslt:undeclared (gslt:dedup (classes:variables $goals)) $parameters))
          ($args (gslt:append $parameters $own))
          ($values (if (== $mode local) "" (gslt:transform-join $objects)))
          ($text (gslt:format "(({}) ({}) (premises {}) {} {} {})"
                   (gslt:transform-join $args) $values
                   (gslt:transform-join $goals) $sort (gslt:transform-text $lhs) (gslt:transform-text $rhs)))
          (($formals $params $conditions $type $a $b) (parse $text))
          ($actual (if (== $mode local) (classes:locals $args)
                       (gslt:list-to-tuple (gslt:append (gslt:tuple-list $params) (gslt:tuple-list (classes:locals $own)))))))
     (let $formals $actual
       (if (== $mode local) (Row (gslt:tuple-list $actual) (Operands $conditions $type $a $b))
           (Operands $conditions $type $a $b)))))

(= (classes:condition $map $goal)
   (case $goal
     (((inhabited $sort) (inhabited (gslt:stage-sort $map $sort)))
      ((inhabited $domain $value)
       (inhabited (gslt:stage-sort $map $domain) (gslt:stage-written-term $map $value)))
      ((form-input $sort $value)
       (form-input (gslt:stage-sort $map $sort) (gslt:stage-written-term $map $value)))
      ((instance-of $left $right)
       (instance-of (gslt:stage-written-term $map $left) (gslt:stage-written-term $map $right)))
      ((scope $sorts $body)
       (scope (gslt:stage-sort $map $sorts) (classes:condition $map $body)))
      ((each $sort $collection $body)
       (each (gslt:stage-sort $map $sort) (gslt:stage-written-term $map $collection)
             (classes:condition $map $body)))
      ($_ (let ($head $args) (decons-atom $goal)
            (case $head
              ((when (gslt:prepend-field when (map-atom $args $item (classes:condition $map $item))))
               (relation
                (let* ((($name $more) (decons-atom $args))
                       (($sorts $terms) (decons-atom $more)))
                  (gslt:query-image $map $name $sorts $terms)))
               ($_2 (if (gslt:stage-binder-head $head)
                       (gslt:rebind $head (classes:condition $map (car-atom $args)))
                       (case $args
                         ((($sort $x $y)
                           (gslt:prepend-field $head ((gslt:stage-sort $map $sort)
                             (gslt:stage-written-term $map $x) (gslt:stage-written-term $map $y))))
                          ($_3 (gslt:bad "malformed operand list in a rule premise" $goal)))))))))))))

; The same locals occur in the premises and on both sides. Abstract
; them together while reducing a mapped rule, then put each local
; back at its original scope. The native comparison still checks the
; complete declaration up to renaming.
(= (classes:reopen $names $depth $term)
   (case (gslt:binder-form $term)
     (((some (Binder $head $_ $body))
       (gslt:rebind $head (classes:reopen $names (+ 1 $depth) $body)))
      (none
       (if (== (get-metatype $term) Expression)
           (map-atom $term $part (classes:reopen $names $depth $part))
           (case (gslt:evidence-index $term)
             (((some $i) (if (< $i $depth) $term
                           (gslt:get-or (gslt:nth $names (- $i $depth)) $term)))
              (none $term))))))))

(= (classes:reduce $names $row $profile)
   (let $body (gslt:alpha-canon LNil (gslt:abstract-scope $names 0 $row))
     (case (classes:applications $body $profile)
       (((Ok $normal)
         (if (== $body $normal) $row
             (classes:reopen (gslt:reverse $names) 0 $normal)))
        ($_ $row)))))

(= (classes:operands-in $map $row $profile)
   (let* (((Row $locals (Operands $ps $sort $lhs $rhs)) (classes:operands local (gslt:guarded-open-rule $row)))
          ($guards (classes:assumptions $map (gslt:receipt-fields premises $ps)))
          ($args (Operands (gslt:stage-sort $map $sort) (gslt:stage-written-term $map $lhs)
                  (gslt:stage-written-term $map $rhs) $guards)))
     (classes:reduce $locals $args $profile)))

; A comparison is a family of inert patterns in a separate program.
; Give each typed reading a distinct rule name and compare all operands
; with the same scope in one take. These probes are never installed in
; the object language. Equalities contribute both orientations.
(= (classes:probe $name $slot $tag $s $x $y $guards)
   (let* (($id (gslt:format "{}.{}" $slot $name))
          ($row (gslt:tagged $tag (LCons $s (LCons $x (LCons $y $guards))))))
     (gslt:format "(transform {} (take {}) (make))\n" (repr $id) (repr $row))))
(= (classes:write-row $key $slot $kind (Operands $s $x $y $guards))
   (let $one (classes:probe $key $slot $kind $s $x $y $guards)
     (if (== $kind drewrite) $one
         (str:concat $one (classes:probe $key (+ $slot 1) $kind $s $y $x $guards)))))
(= (classes:rows $key $map $tag LNil $profile) "")
(= (classes:rows $key $map $tag (LCons $row $rest) $profile)
   (str:concat (classes:write-row $key (* 2 (gslt:length $rest)) $tag (classes:operands-in $map $row $profile))
               (classes:rows $key $map $tag $rest $profile)))

(= (classes:site-labels LNil) LNil)
(= (classes:site-labels (LCons ($name $id) $more))
   (let $label (str:byte-slice $name (+ 1 (str:find-index "." $name)) (str:byte-length $name))
     (LCons ($label $id) (classes:site-labels $more))))
(= (classes:typed-index $prefix $text)
   (let $program (str:concat "(native-binder lam)\n" $text)
   (case (tcalc:rule-classes $program)
     (((RuleClasses $rows)
       (let $pairs (classes:site-labels (gslt:tuple-list $rows))
         (ClassIndex (gslt:str-map-build $pairs)
                     (gslt:str-map-build (classes:receivers $prefix $pairs)))))
      ($other none)))))

(= (classes:source-rows (SourceReading $source $formations) (drewrite $rule))
   (let (Readings $_ $rows) (gslt:rewrite-readings $source $rule) $rows))
(= (classes:source-rows (SourceReading $source $formations) (dequation $rule))
   (let (Alternatives $rows $_) (gslt:law-readings $source $formations $rule) $rows))

(= (classes:line $profile $map $source $candidate ($tag $rule))
   (case (classes:source-rows $source ($tag $rule))
     (((LCons $row $rest)
       (Ok (classes:rows $candidate $map $tag (LCons $row $rest) $profile)))
      ($empty none))))
(= (classes:lines $profile $prefix $tag $map $source LNil) LNil)
(= (classes:lines $profile $prefix $tag $map $source (LCons $rule $rest))
   (let* ((($_ $name $_2 $_3 $_4 $_5 $_6) $rule)
          ($candidate (if (== $prefix none) $name (classes:key $prefix $tag $name)))
          ($line (classes:line $profile $map $source $candidate ($tag $rule)))
          ($tail (classes:lines $profile $prefix $tag $map $source $rest)))
     (case $line
       (((Ok $text) (LCons $text $tail))
        ($other $tail)))))

(= (classes:all-lines $profile $prefix $map (language $n $ts $ops $equations $rules) $formations)
   (let $source (SourceReading (language $n $ts $ops $equations $rules) $formations)
     (str:join "" (gslt:list-to-tuple
       (gslt:append (classes:lines $profile $prefix dequation $map $source $equations)
                    (classes:lines $profile $prefix drewrite $map $source $rules))))))

(= (classes:prepare $profile $prefix $map $source-program $source $formations $text $target $marked)
   (let* (($same (and (== $map (gslt:interp-empty)) (== $source-program $text)))
          ($received (classes:all-lines $profile none (gslt:interp-empty) $target $marked))
          ($probes (if $same $received (str:concat $received
                   (classes:all-lines $profile $prefix $map $source $formations)))))
     (Comparison $prefix $same (Catalogue $received (classes:typed-index $prefix $probes)) $profile none)))

; A named image must cover every class of the mapped source rule.
; In particular equality of the endpoints of one example cannot
; justify an action on all instances of that rule.
(= (classes:requested $map drewrite $label) (gslt:lookup-type (gslt:interp-rules $map) $label))
(= (classes:requested $map dequation $label) none)

(= (classes:matching none $table $label $candidate $tag)
   (classes:family $table $label $candidate $tag))
(= (classes:matching (some $chosen) (ClassIndex $labels $_) $label $candidate drewrite)
   (case (gslt:str-map-get $labels $candidate)
     ((LNil none)
      ($wanted (classes:cover $labels $wanted (LCons $chosen LNil))))))

; Failed batch comparisons and widened premises both go through the
; same source instances. Reinterpreting an unqualified literal in the
; receiver could silently remove one of the obligations.
(= (classes:find (Comparison $prefix $same (Catalogue $received $index) $profile $_receivers) $mode $map $source $program
      ($tag ($kind $label $types $premises $lhs $rhs $scope)))
   (let* (($guards (if (== $mode paths) (gslt:as-path-premises $premises) $premises))
          ($grades (gslt:grades (gslt:rule-calls $kind $types $guards $lhs $rhs)))
          ($cached (and (not (== $index none)) (== $guards $premises)))
          ($candidate (if (and $cached $same) $label (classes:key $prefix $tag $label)))
          ($actual (if $cached $index
            (case (classes:line $profile $map $source $candidate ($tag ($kind $label $types $guards $lhs $rhs $scope)))
              (((Ok $text) (classes:typed-index $prefix (str:concat $received $text)))
               ($_ none))))))
     (case $actual
       ((none none)
        ($table (case (classes:matching (classes:requested $map $tag $label) $table $label $candidate $tag)
           (((some (ByReading $sites)) (some (ReadingImages $label (classes:direct $label $grades $sites))))
            ((some $selected) (some (GuardedImage $label $selected $grades (LCons LNil LNil))))
            (none none))))))))

; A contextual image or a change of premise requires comparing
; the modified declaration with the receiver.
(= (classes:isolated $target $program $candidate $label $declaration)
   (case (gslt:guarded-declaration-text $target $candidate $declaration)
     (((Ok $text)
       (case (classes:typed-index $candidate (str:concat (classes:all-lines "" none (gslt:interp-empty) $target LNil) $text))
         ((none none)
          ($index (classes:select $index $label $candidate)))))
      ($other none))))

(= (gslt:guarded-target $mode $target $program $candidate
     ($tag ($kind $label $types $premises $lhs $rhs $scope)))
   (let $guards (if (== $mode paths) (gslt:as-path-premises $premises) $premises)
     (case (classes:isolated $target $program $candidate $label
              ($tag ($kind $label $types $guards $lhs $rhs $scope)))
       (((some $chosen)
         (some (GuardedImage $label $chosen (gslt:grades (gslt:rule-calls $kind $types $guards $lhs $rhs)) (LCons LNil LNil))))
        (none none)))))

; One grade for each compiled premise, in the order of the citations.
(= (gslt:grades LNil) LNil)
(= (gslt:grades (LCons $premise $rest)) (LCons (gslt:premise-grade $premise) (gslt:grades $rest)))

; A contextual operator image can introduce a beta redex. When the
; class comparison is inconclusive, check the selected contraction on
; each rigid open instance, citing the premises in their original order.
; A named interpretation has an additional obligation. An existential
; proof of the same endpoint by a different contraction will not do.
; Read the admitted extensions of the actual walk until the indicated
; occurrence has answered or every branch has finished. The queue is
; in breadth order. End of allowance preserves all undecided cases.
(= (classes:phase $prefix $chosen start $name)
   (if (== $name (str:concat $prefix "enter")) dispatch none))
(= (classes:phase $prefix $chosen dispatch $name)
   (if (or (== $name (str:concat $prefix "once"))
           (== $name (str:concat $prefix "once.across"))) contract none))
(= (classes:result (Selected $_) $past reached) yes)
(= (classes:phase $prefix (Selected $chosen) contract $name)
   (if (== $name $chosen) nested none))
(= (classes:phase $prefix $chosen nested $name)
   (if (== $name (str:concat $prefix "enter")) end nested))
(= (classes:phase $prefix $chosen end $name)
   (if (== $name (str:concat $prefix "accept")) final none))
(= (classes:phase $prefix $chosen final $name) none)
(= (classes:push $prefix $chosen $state $past LNil $more) $more)
(= (classes:push $prefix $chosen $state $past (LCons (Choice $name $row) $others) $more)
   (let* (($phase (classes:phase $prefix $chosen $state $name))
          ($tail (if (== $phase none) $more (LCons ($phase (LCons $row $past)) $more))))
     (classes:push $prefix $chosen $state $past $others $tail)))
(= (classes:visit $text $id $site LNil LNil $fuel $closed)
   (if $closed no pending))
(= (classes:visit $text $id $site LNil (LCons $x $xs) $fuel $closed)
   (classes:visit $text $id $site (gslt:reverse (LCons $x $xs)) LNil $fuel $closed))
(= (classes:visit $text $id $site (LCons ($phase $past) $queue) $more $fuel $closed)
   (if (<= $fuel 0) pending
       (case (walk:extend $text $past $fuel)
         (((Next $left $done $options)
           (let $tail (classes:push $id $site $phase $past $options $more)
             (classes:visit $text $id $site $queue $tail $left (and $done $closed))))
          ((Reached $_ $answer)
           (if (== $phase final) (classes:result $site $past $answer) pending))
          ($other pending)))))
(= (classes:site-proof $program $chosen $open $goal $profile)
   (let* (((UnderProgram $code $given) (suppose:program (mapping:body-text $program) $open))
          ($text (stage:program (UnderProgram $code $given) "" $goal))
          ($prefix (image:unused $code "stage.")))
     (classes:visit $text $prefix (Selected $chosen) (LCons (start LNil) LNil) LNil
                    (gslt:image-rank-limit $profile) True)))

(= (classes:verify $map $program $chosen $profile LNil) (Ok))
(= (classes:verify $map $program $chosen $profile (LCons $row $rest))
   (let* (($rule (gslt:guarded-open-rule $row))
          ((OpenRule $_ $_2 $_3 $_4 (rewrite $label $context $_5 $_6 $_7 $_8)) $rule))
     (case (classes:boundary $map $rule ~> $profile)
       (((Ok (obligation $given (prove $sort $a ~> $b)))
         (let* (($params (gslt:tagged parameters (gslt:inference-names $context)))
                ($open (schematic $params $given)))
           (case (classes:site-proof $program $chosen $open (prove $sort $a ~> $b) $profile)
             ((yes (classes:verify $map $program $chosen $profile $rest))
              (no (gslt:bad "the selected rewrite does not cover the source rule" ($label $chosen)))
              (pending (TransportPending selected-path ($label $chosen)))))))
        ($bad $bad)))))

(= (classes:explicit $mode $map $program $chosen $profile $source
      (drewrite (rewrite $label $ctx $ps $src $dst $binding)))
   (let $conditions (if (== $mode paths) (gslt:as-path-premises $ps) $ps)
     (case (classes:source-rows $source (drewrite (rewrite $label $ctx $conditions $src $dst $binding)))
       ((LNil (gslt:bad "the selected rule has no direct contraction image" ($label $chosen)))
        ($rows (case (classes:verify $map $program $chosen $profile $rows)
                 (((Ok) (some (GuardedImage $label $chosen
                          (gslt:grades (gslt:rule-calls rewrite $ctx $conditions $src $dst)) (LCons LNil LNil))))
                  ($bad $bad))))))))

; A receiving declaration may use fewer premises, use them in another
; order, or cite one twice. Each of its parameters stands for one name of
; the source. Line up the sides first. Then find a source premise for
; each of its premises. The declaration with the chosen premises is
; compared with the receivers again.
(= (classes:local $term)
   (if (== (get-metatype $term) Symbol) (str:starts-with (repr $term) "$") False))
(= (classes:private $term)
   (if (== (get-metatype $term) Symbol) (str:starts-with (repr $term) "$!") False))
(= (classes:rename $x $y $names)
   (if (or (classes:local $x) (classes:local $y))
       (if (and (and (classes:local $x) (classes:local $y))
                (or (classes:private $x) (not (classes:private $y))))
           (case (gslt:lookup-type $names $x)
             ((none (some (LCons ($x $y) $names)))
              ((some $old) (if (gslt:same $old $y) (some $names) none))))
           none)
       (if (and (== (get-metatype $x) Expression) (== (get-metatype $y) Expression))
           (classes:rename-all (gslt:tuple-list $x) (gslt:tuple-list $y) $names)
           (if (gslt:same $x $y) (some $names) none))))
(= (classes:rename-all $xs $ys $names)
   (case (Pair $xs $ys)
     (((Pair LNil LNil) (some $names))
      ((Pair (LCons $x $more) (LCons $y $rest))
       (case (classes:rename $x $y $names)
         (((some $next) (classes:rename-all $more $rest $next)) (none none))))
      ($_ none))))

; A needed premise that agrees with no given one ends the search before
; any choices are combined.
(= (classes:supplied LNil $given $names) True)
(= (classes:supplied (LCons $need $needs) $given $names)
   (if (classes:supplies $need $given $names) (classes:supplied $needs $given $names) False))
(= (classes:supplies $need LNil $names) False)
(= (classes:supplies $need (LCons (Pair $slot $premise) $rest) $names)
   (if (== (classes:rename $need $premise $names) none) (classes:supplies $need $rest $names) True))

; Matching premises are used in declaration order, and the first one
; again only when no unused one fits.
(= (classes:cite LNil $given $free $names) (some (Citations LNil $names)))
(= (classes:cite (LCons $need $needs) $given $free $names)
   (classes:cite-one $need $needs $given $free $names (gslt:append $free (gslt:undeclared $given $free))))
(= (classes:cite-one $need $needs $given $free $names LNil) none)
(= (classes:cite-one $need $needs $given $free $names (LCons (Pair $slot $premise) $others))
   (case (classes:rename $need $premise $names)
     (((some $next)
       (case (classes:cite $needs $given (classes:without $slot $free) $next)
         (((some (Citations $slots $pairs)) (some (Citations (LCons $slot $slots) $pairs)))
          (none (classes:cite-one $need $needs $given $free $names $others)))))
      (none (classes:cite-one $need $needs $given $free $names $others)))))
(= (classes:without $slot LNil) LNil)
(= (classes:without $slot (LCons (Pair $here $premise) $rest))
   (if (== $slot $here) $rest (LCons (Pair $here $premise) (classes:without $slot $rest))))

(= (classes:receiving-rows $target $tag $decls)
   (let* (($rule (gslt:choose-formation $decls))
          (($kind $_2 $types $ps $x $y $_3) $rule))
     (if (and (== $ps LNil) (== (gslt:missing-domains $kind $types $ps $x $y) LNil)) (empty)
         (let (Row $_4 (Operands $conditions $sort $a $b))
              (classes:operands local (gslt:guarded-open-rule
                (gslt:choose-formation (classes:source-rows (SourceReading $target LNil) ($tag $rule)))))
           (gslt:alpha-canon LNil ($sort $a $b $conditions))))))

; Read these declarations once for all rules of the source, and only if
; a rule has no direct match. A premise that becomes a path has none in
; the index.
(= (classes:with-receivers $mode (Comparison $prefix $same $index $profile $_receivers) $map
      (language $_ $_2 $_3 $equations $rules) (language $name $types $terms $laws $steps))
   (let* (($comparison (Comparison $prefix $same $index $profile none))
          ($target (language $name $types $terms $laws $steps)))
     (Comparison $prefix $same $index $profile
       (gslt:receiver-lists (classes:receivers-for $mode $comparison $map $target dequation $equations $laws)
                  (classes:receivers-for $mode $comparison $map $target drewrite $rules $steps)))))
(= (classes:receivers-for $mode $comparison $map $target $tag $sources $decls)
   (if (and (or (== $mode steps) (not (classes:would-widen $sources)))
            (classes:all-direct $comparison $map $tag $sources))
       LNil
       (gslt:tuple-list (collapse (classes:receiving-rows $target $tag $decls)))))
(= (classes:all-direct $comparison $map $tag LNil) True)
(= (classes:all-direct (Comparison $prefix $same $index $profile $receivers) $map $tag
      (LCons ($_ $label $_2 $_3 $_4 $_5 $_6) $rest))
   (if (classes:has-direct $index $map $tag $label (if $same $label (classes:key $prefix $tag $label)))
       (classes:all-direct (Comparison $prefix $same $index $profile $receivers) $map $tag $rest)
       False))
; A declaration of a context alone is not in the index.
(= (classes:has-direct (Catalogue $_ $index) $map $tag $label $key)
   (case $index
     (((ClassIndex $labels $receiving)
       (or (== (gslt:str-map-get $labels $key) LNil)
           (not (== (classes:matching (classes:requested $map $tag $label) $index $label $key $tag) none))))
      ($_ False))))

; A shared answer can serve two independent tests. Keep each receiver's
; private names distinct in the comparison, even when both tests cite
; the very same source premise. Shared names still have to agree.
(= (classes:instance $pairs $value)
   (if (== (get-metatype $value) Expression)
       (map-atom $value $part (classes:instance $pairs $part))
       (if (classes:private $value) $value (gslt:get-or (gslt:lookup-type $pairs $value) $value))))

(= (classes:selections $sides $given LNil) LNil)
(= (classes:selections $sides $given (LCons ($sort $a $b $conditions) $rows))
   (let $tail (classes:selections $sides $given $rows)
     (case (classes:rename ($sort $a $b) $sides LNil)
       (((some $names)
         (let $needs (gslt:receipt-fields premises $conditions)
           (case (if (classes:supplied $needs $given $names) (classes:cite $needs $given $given $names) none)
             (((some (Citations $slots $pairs))
               (LCons (Selection $slots (classes:instance $pairs $needs)) $tail))
              (none $tail)))))
        (none $tail)))))

(= (classes:number LNil $i) LNil)
(= (classes:number (LCons $x $xs) $i) (LCons (Pair $i $x) (classes:number $xs (+ $i 1))))

(= (classes:select-row $job $base LNil) none)
(= (classes:select-row $job $base (LCons (Selection $slots $guards) $rest))
   (let* (((gslt:premise-search $map $tag $label $grades $key $program $_ $_2) $job)
          ((Operands $sort $a $b $given) $base)
          ($text (classes:write-row $key 0 $tag (Operands $sort $a $b $guards))))
     (case (case (classes:typed-index $key (str:concat $program $text))
             ((none none)
              ($index (classes:matching (classes:requested $map $tag $label) $index $label $key $tag))))
       (((some $chosen)
         (some (GuardedImage $label $chosen (classes:plan $grades (gslt:length $given) $slots) (LCons LNil LNil))))
        (none (classes:select-row $job $base $rest))))))

; The premises after the calls ask for values.
(= (classes:plan $grades $count $slots)
   (if (== $slots (gslt:range-from 0 $count)) $grades
       (gslt:premise-selection
         (gslt:select-ports $slots (gslt:append $grades (gslt:replicate (- $count (gslt:length $grades)) exact LNil)))
         $count $slots)))

(= (classes:select-rows $job LNil) (some LNil))
(= (classes:select-rows $job (LCons $row $rest))
   (let* (((gslt:premise-search $map $_ $_2 $grades $_3 $_4 $profile $receivers) $job)
          ($base (classes:operands-in $map $row $profile))
          ((Operands $sort $a $b $given) $base)
          (($sort1 $a1 $b1 $given1) (gslt:alpha-canon LNil ($sort $a $b (gslt:tagged premises $given))))
          ($options (LCons (Selection (gslt:range-from 0 (gslt:length $given)) $given)
                      (LCons (Selection LNil LNil)
                        (classes:selections ($sort1 $a1 $b1)
                          (classes:number (gslt:receipt-fields premises $given1) 0) $receivers)))))
     (case (classes:select-row $job $base (gslt:dedup $options))
       (((some $image)
         (case (classes:select-rows $job $rest)
           (((some $tail) (some (LCons $image $tail))) (none none))))
        (none none)))))

(= (classes:project $receivers $mode $map $source $program $key $profile
    ($tag ($kind $name $types $ps $x $y $scope)))
   (if (and (== $ps LNil) (== (gslt:missing-domains $kind $types $ps $x $y) LNil)) none
       (let* (($guards (if (== $mode paths) (gslt:as-path-premises $ps) $ps))
              ($rows (classes:source-rows $source ($tag ($kind $name $types $guards $x $y $scope))))
              ($job (gslt:premise-search $map $tag $name (gslt:grades (gslt:rule-calls $kind $types $guards $x $y)) $key $program $profile
                      (case $receivers
                        (((gslt:receiver-lists $laws $steps) (if (== $tag drewrite) $steps $laws)) ($_ LNil))))))
         (case (classes:select-rows $job $rows)
           (((some (LCons $one LNil)) (some $one))
            ((some (LCons $one $rest)) (some (ReadingImages $name (LCons $one $rest))))
            ($_2 none))))))

(= (classes:direct-image $comparison $mode $map $source $program $key $profile $declaration)
   (case (classes:find $comparison $mode $map $source $program $declaration)
     ((none (let (Comparison $_ $_2 (Catalogue $received $_3) $_4 $receivers) $comparison
              (classes:project $receivers $mode $map $source $received $key $profile $declaration)))
      ($found $found))))

(= (gslt:guarded-declaration-image $mode $map $source $target $program $comparison $phase $profile $label $declaration)
   (case (classes:requested $map (car-atom $declaration) $label)
     (((some (by $direction $proof))
       (classes:bundle $label
         (gslt:conditional-images (by $direction $proof) $mode $map $source $program $declaration $profile)))
      ($_ (classes:choose $mode $map $source $target $program $comparison $phase $profile $label $declaration)))))

(= (classes:choose $mode $map $source (language $name $types $terms $equations $rules) $program $comparison $phase $profile $label $declaration)
   (let* (($target (language $name $types $terms $equations $rules))
          ((Comparison $prefix $_ $_2 $_3 $_receivers) $comparison)
          ($candidate (str:concat $prefix "Guard"))
          ($mapped (gslt:edit-declaration $map $declaration))
          ($match (classes:direct-image $comparison $mode $map $source $program $candidate $profile $declaration))
          ; A certified single step is also a path of length one.
          ; Weakening at a consumer leaves the producer's grade intact.
          ($aligned (case (Pair $match $mapped)
                      (((Pair none ($_4 ($_5 $_6 $_7 $ps $_8 $_9 $_10)))
                        (if (or (== $mode paths) (== $ps (gslt:as-path-premises $ps))) none
                            (classes:direct-image $comparison paths $map $source $program $candidate $profile $declaration)))
                       ($_19 $match))))
          ($image (case (Pair (classes:requested $map (car-atom $declaration) $label) $aligned)
                    (((Pair (some $chosen) none) (classes:explicit $mode $map $program $chosen $profile $source $declaration))
                     ((Pair none none) (case $declaration
                             ((($_11 ($_12 $_13 $_14 LNil $_15 $_16 $_17)) none)
                              ($other (gslt:contextual-image (Through $map $source $declaration $profile)
                                        $mode $target (mapping:body-text $program) $candidate $mapped)))))
                     ((Pair $_18 $direct) $direct)))))
     (case $image
       (((some $rule) (Ok (LCons $rule LNil)))
        (none (classes:bundle $label (gslt:open-declaration-image $mode $map $source $target $program
                  $phase $profile $declaration $mapped)))
        ($bad $bad)))))

; If the two images coincide, a path or equality proof needs no
; hypotheses. Use the source telescope even for variables erased from
; both ends. A one-step interpretation still owes a proper firing.
(= (gslt:open-declaration-image $mode $map (SourceReading $source $formations) $target $program $phase $profile $raw $image)
   (let* (($reading (SourceReading (literal:at $source (literal:label $raw)) $formations))
          (($_ ($kind $_3 $ctx $ps $x $y $_4)) $raw)
          ; Residual domains are real hypotheses of the emitted rule.
          ; Even with no written premises, a receiver can discharge
          ; some of them and cite the others at their original indices.
          ($uses (if (and (== $ps LNil)
                       (not (== (gslt:missing-domains $kind $ctx $ps $x $y) LNil)))
                    (gslt:derive-conditional-image $mode $map $reading $program $raw $profile)
                    none)))
     (case $uses
       (((some $proofs) (Ok $proofs))
        (none (gslt:image-in $mode $map $reading $target $program $phase $profile $raw $image))))))
(= (gslt:image-in $mode $map (SourceReading $source $formations) $target $program $phase $profile
     ($tag ($kind $label $types $premises $lhs $rhs $binding))
     ($tag ($kind $label $ctx $guards $left $right $scope)))
   (if (or (gslt:object-boundary $premises $lhs $rhs)
           (and (or (== $kind equation) (not (== $mode steps)))
                (and (== $left $right) (gslt:object-boundary LNil $left $right))))
       (let* (($eq (== $kind equation))
              ($declaration ($tag ($kind $label $types $premises $lhs $rhs $binding)))
              ($direction (if $eq = (if (== $mode steps) ~> ~>*)))
              ($forms (gslt:dedup (gslt:tuple-list (collapse
                 (let (gslt:plan $_calls $_mask $_seen $read)
                      (gslt:reading-plan $kind $source $types $lhs $rhs $premises)
                   (gslt:structural-formation $formations
                     (gslt:rule-formation (if $eq homogeneous rewrite) directional $source
                       $types $read LNil $lhs $rhs))))))))
         (if (== $forms LNil) (TransportPending $phase $label)
             (gslt:object-images $map $source $target $program $declaration $forms $direction $profile)))
       (case (gslt:derive-conditional-image $mode $map (SourceReading $source $formations) $program
               ($tag ($kind $label $types $premises $lhs $rhs $binding)) $profile)
         (((some $proofs) (Ok $proofs)) (none (TransportPending $phase $label))))))

; The same written equation can have a structural reading at a vector
; sort and a typed judgment at the sort of a collection constructor.
; The latter already travels as an inference. Reuse the compiler's split.
(= (gslt:structural-formation $formations (Formation $s $t $ctx $left $right))
   (if (== (gslt:formation-for $formations $s) none)
       (Formation $s $t $ctx $left $right)
       (empty)))

; Resolve dependencies in the source before applying the interpretation.
; In particular an implicit occurrence under two binders can stand for a
; binary function. The order of its arguments may differ at each use.
(= (gslt:rule-schema $language (drewrite (rewrite $label $types $premises $lhs $rhs $binding)) $form)
   (let* (($plan (gslt:reading-plan rewrite $language $types $lhs $rhs $premises))
          ((Instance $_ $_2 $_3 $_4 $schema) (gslt:form-rewrite $language
             (rewrite $label $types $premises $lhs $rhs $binding) $plan $form)))
     $schema))
(= (gslt:rule-schema $language (dequation (equation $label $types $premises $lhs $rhs $binding)) $form)
   (let* (($plan (gslt:reading-plan equation $language $types $lhs $rhs $premises))
          ((EquationInstance $_ $_2 $_3 $_4 $_5 $schema) (gslt:form-equation-at $language
             (equation $label $types $premises $lhs $rhs $binding) $plan $form)))
     $schema))

(= (gslt:object-images $map $source $target $program $declaration LNil $direction $profile) (Ok LNil))
(= (gslt:object-images $map $source $target $program $declaration (LCons $form $rest) $direction $profile)
   (let* (((Formation $s $t $ctx $left $right) $form)
          ($schema (gslt:rule-schema $source $declaration $form))
          ((rewrite $label $_ $_2 $lhs $rhs $spec) $schema)
          ($given (gslt:explicit-rule-context $spec $ctx))
          ($a (gslt:explicit-rule-pattern $schema $left left 0 LNil $lhs))
          ($b (gslt:explicit-rule-pattern $schema $right right 0 LNil $rhs)))
     (case (gslt:rule-image $map $target $program $label $a $b
             (Formation $s $t $given $left $right) $direction $profile)
       (((Ok $image)
         (case (gslt:object-images $map $source $target $program $declaration $rest $direction $profile)
           (((Ok $tail) (Ok (LCons $image $tail))) ($other $other))))
        ($other $other)))))

(= (gslt:rule-image $map $target $program $label $lhs $rhs
     (Formation $source $target-sort $ctx $left $right) $direction $profile)
   (let* (($type (gslt:edit-annotation $map $source))
          ($result (gslt:edit-annotation $map $target-sort))
          ($given (gslt:edit-context $map $ctx))
          ($env (gslt:rigid-environment $given))
          ($from (gslt:object-in $target $type $given $env (gslt:edit-pattern $map 0 $lhs)))
          ($to (gslt:object-in $target $result $given $env (gslt:edit-pattern $map 0 $rhs))))
     (case (Pair $from $to)
       (((Pair (gslt:invalid $why $detail) $other) (gslt:bad $why ($label $detail)))
        ((Pair $first (gslt:invalid $why $detail)) (gslt:bad $why ($label $detail)))
        ((Pair (gslt:bad $why $detail) $_) (gslt:bad $why ($label $detail)))
        ((Pair $_2 (gslt:bad $why $detail)) (gslt:bad $why ($label $detail)))
        ((Pair $a $b)
         (let* (($sort (gslt:rigid-endpoint-sorts $env $type $result))
                ($names (gslt:inference-names $ctx))
                ($claim (prove (parse $sort) (parse $a) $direction (parse $b))))
           (case (gslt:derive-rule-image $program $label $names (premises) $claim $profile)
             (((Ok $proof) (Ok (RuleImage $label $names $proof)))
              ($other $other)))))))))

; Keep the enclosing derivation whenever the final computation cites
; judgments. Its parents were checked under the same schematic names.
(= (gslt:rule-conclusion $checked)
   (case $checked
     (((prove $s $x $op $y $w) (some $checked))
      ($receipt
       (case (gslt:computation-root $receipt)
         (((Root $s $x $op $y (prove $s $x $op $y $w) (Enclosing LNil LNil $_ $_2 LNil))
           (some (prove $s $x $op $y $w)))
          ((Root $s $x $op $y $_3 $_4) (some (prove $s $x $op $y $receipt)))
          ($_5 none)))))))

; The formal names used by template substitution also determine the
; unknown supports in the proof, even for an unconditional declaration.
(= (gslt:derive-rule-image $program $label $names $premises $claim $profile)
   (let $open (schematic (gslt:tagged parameters $names) $premises)
     (gslt:derive-under $program $label $open $claim $profile)))

(= (mapping:body-text $program)
   (case $program (((IndexedPage $text $_) $text) ((GuardedPage $text $_ $_1) $text) ($raw $raw))))

; Keep the actual Transform word for concrete transport. For an open
; guarded rule the declaration checker must also establish the same
; judgment under arbitrary substitution of the source parameters.
(= (mapping:universal $lang $page $label (schematic $params $ps) $claim $profile $result)
   (case $result
     (((Ok $proof)
       (if (== (gslt:receipt-fields parameters $params) LNil) $result
           (case (gslt:inference-program $lang $page LNil)
             (((Compiled $_ $_1 $text)
               (case (receipt:derive-under $text $label (schematic $params $ps) $claim $profile)
                 (((Ok $_2) $result) ($miss (TransportPending rule-image $label)))))
              ($bad $bad)))))
      ($miss $miss))))

(= (gslt:replay-under $program $label $open $claim $profile)
   (case $program
     (((IndexedPage $_ $text) (receipt:replay-under $text $label $open $claim $profile))
      ((GuardedPage $text $lang $page)
       (let (prove $s $x $op $y $_w) $claim
         (mapping:universal $lang $page $label $open (prove $s $x $op $y) $profile
           (mapping:replay-under $text $label $open $claim $profile))))
      ($body (mapping:replay-under $body $label $open $claim $profile)))))
(= (gslt:derive-under $program $label $open $claim $profile)
   (case $program
     (((IndexedPage $_ $text) (receipt:derive-under $text $label $open $claim $profile))
      ((GuardedPage $text $lang $page)
       (mapping:universal $lang $page $label $open $claim $profile
         (mapping:derive-under $text $label $open $claim $profile)))
      ($body (mapping:derive-under $body $label $open $claim $profile)))))

; A schematic derivation uses the usual path program, with temporary
; rules for just the supplied premises. Replay in that same scope is
; required before a derivation can stand for a rule image.
(= (mapping:replay-under $program $label $open (prove $s $x $op $y $witness) $profile)
   (let $claim (prove $s $x $op $y)
     (if (gslt:map-section witness $witness)
         (case (cited:resolve $program $open $claim $witness $profile)
           (((Matched $word) (gslt:check-under $program $label $open $claim $word $profile))
            (pending (TransportPending rule-image $label))
            ((TransportPending $phase $issue) (TransportPending $phase $issue))
            ($_ (gslt:bad "the target does not replay the image of the rule" ($label invalid-witness)))))
         (gslt:check-under $program $label $open $claim $witness $profile))))
(= (gslt:check-under $program $label $open (prove $s $x $op $y) $witness $profile)
   (let* (($text (suppose:program $program $open))
          ($claim (prove $s $x $op $y)))
     (case (stage:check $text "" $claim $witness $profile)
       (((Found reached $_ $_2) (Ok (prove $s $x $op $y $witness)))
        ((Exhausted $_3) (gslt:bad "the target does not replay the image of the rule" ($label invalid-witness)))
        ($rest (TransportPending rule-image $label))))))

(= (mapping:derive-under $program $label $open (prove $type $a $direction $b) $profile)
   (let $text (suppose:program $program $open)
     (case (stage:search $text "" (prove $type $a $direction $b) $profile)
       (((Found reached $proof $_1)
         (gslt:replay-under $program $label $open (prove $type $a $direction $b $proof) $profile))
        ((Exhausted $_2) (gslt:bad (case $direction
           ((= "the target cannot derive the image of the equation")
            (~> "the target cannot derive one step for the rewrite")
            (~>* "the target cannot derive a path for the rewrite"))) $label))
        ($other (TransportPending rule-image $label))))))

(= (gslt:equation-indices $count $depth)
   (if (== $count 0) LNil
       (LCons (gslt:bound-index-atom (+ $depth (- $count 1))) (gslt:equation-indices (- $count 1) $depth))))

(= (gslt:equation-apply $function $count $depth)
   (if (== $count 0) $function
       (gslt:prepend-field @apply (gslt:tagged $function (gslt:equation-indices $count $depth)))))

(= (gslt:equation-variables LNil $next) LNil)
(= (gslt:equation-variables (LCons $name $rest) $next)
   (LCons (token (format-args "$operand{}" ($next))) (gslt:equation-variables $rest (+ $next 1))))

(= (gslt:equation-index-tokens LNil) LNil)
(= (gslt:equation-index-tokens (LCons $index $rest))
   (LCons (token (repr $index)) (gslt:equation-index-tokens $rest)))

; Render a matcher from one lexical variable list. The MeTTa evaluator
; freshens variables in data, so the native variable tokens carry spelling.
(= (gslt:equation-pattern $bindings $ambient $depth $term)
   (case $term
     ((((Free $type) $name)
       (case (gslt:lookup-type $bindings $name)
         (((some $value)
           (if (== $ambient 0) $value
               (form (LCons (token "@apply") (LCons $value
                 (gslt:equation-index-tokens (gslt:equation-indices $ambient $depth)))))))
          (none (token (repr $term))))))
      ($other
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (form (LCons (token (repr $head))
             (LCons (gslt:equation-pattern $bindings $ambient (+ $depth 1) $body) LNil))))
          (none (if (== (get-metatype $term) Expression)
                    (form (gslt:equation-pattern-list $bindings $ambient $depth (gslt:tuple-list $term)))
                    (token (repr $term))))))))))

(= (gslt:equation-pattern-list $bindings $ambient $depth LNil) LNil)
(= (gslt:equation-pattern-list $bindings $ambient $depth (LCons $term $rest))
   (LCons (gslt:equation-pattern $bindings $ambient $depth $term)
     (gslt:equation-pattern-list $bindings $ambient $depth $rest)))

(= (gslt:equation-pattern-lambdas $body $count)
   (if (== $count 0) $body
       (form (LCons (token "lam") (LCons (gslt:equation-pattern-lambdas $body (- $count 1)) LNil)))))

; An operand at a place is an abstraction over the names available there.
; Raising the variables in a pair of boundary terms lets the native matcher
; recover one joint instantiation, even inside a binder.
(= (gslt:equation-substitution $bindings $ambient $depth $term)
   (case $term
     ((((Free $type) $name)
       (case (gslt:lookup-type $bindings $name)
         (((some $value) (gslt:equation-apply $value $ambient $depth))
          (none ((Free $type) $name)))))
      ($other
       (case (gslt:binder-form $term)
         (((some (Binder $head $label $body))
           (gslt:rebind $head (gslt:equation-substitution $bindings $ambient (+ $depth 1) $body)))
          (none (if (== (get-metatype $term) Expression)
                    (map-atom $term $part (gslt:equation-substitution $bindings $ambient $depth $part)) $term))))))))

; A newly derived premise sees both the enclosing premise telescope
; and any further binders crossed while locating this occurrence.
(= (gslt:rule-sorts $map $frames)
   (case (gslt:lookup-type (gslt:interp-collections $map) caller-domains)
     ((none (gslt:place-sorts $map $frames LNil))
      ((some $caller)
       (case (gslt:place-sorts $map $frames LNil)
         (((some $local)
           (case (gslt:extend-caller $caller $local)
             (((Pi $_ $_2) none)
              ($all (some (gslt:receipt-fields sorts $all))))))
          (none none)))))))

(= (gslt:instantiate-rule-image $map $frames (RuleImage $label $formals $proof)
     $left $right $ambient $profile)
   (gslt:instantiate-rule-image $map $frames
     (RuleApplication (RuleImage $label $formals $proof) LNil $ambient) $left $right $ambient $profile))

(= (gslt:instantiate-rule-image $map $frames
     (RuleApplication (RuleImage $label $formals (prove $sort $a $op $b $witness)) $given $depth)
     $actual-left $actual-right $ambient $profile)
   (if (== $depth $ambient)
       (if (and (gslt:alpha-eq $actual-left $actual-right) (== $witness (witness)))
           (Ok (witness))
           (case (gslt:instantiate-rule-witness $map $label $formals $a $b $witness
                    $actual-left $actual-right $ambient $profile)
             (((Ok $body)
               (case (gslt:rule-sorts $map $frames)
                 (((some $sorts) (gslt:open-rule-body $given $sorts $op $body))
                  (none (TransportPending frame-domains $label)))))
              ($bad $bad))))
       (TransportPending guarded-scope-mapping $label)))

; A premise of the receiving rule can cite an entire derivation.
; Label just the judgment ports, before plugging the caller's proofs.
; The two sides have separate, local numbering until they are linked.
(= (gslt:visit-port (RulePorts $graph) $port)
   (Pair (case $port (((judgment $slot) (RuleParent $graph $slot)) ($_ $port)))
         (RulePorts $graph)))

(= (gslt:open-rule-body $given $sorts $op $body)
   (if (== (car-atom $body) witness)
       (gslt:apply-rule-premises $given $sorts $op $body)
       (case (gslt:computation-root $body)
         (((Root $_ $_2 $_3 $_4 $claim (Enclosing LNil $rev $mode $site (LCons $uses LNil)))
           (let* (($graph (RuleGraph $mode $site $sorts $rev (gslt:receipt-fields parents $uses)))
                  ((Pair (prove $_5 $_6 $_7 $_8 $witness) $_9) (gslt:walk-claim (RulePorts $graph) $claim)))
             (gslt:apply-rule-premises $given $sorts $op $witness)))
          ($_10 (TransportPending rule-image-dependencies $body))))))

(= (gslt:apply-rule-premises $given $sorts $op $witness)
   (let $open (gslt:discharge-witness $given $sorts $sorts declared $op $witness)
     (case (gslt:bad-in $open) (((some $bad) $bad) (none (Ok $open))))))

; A formal absent from both the boundary and its proof has no
; instantiation to recover. In particular a target can discharge a
; former inhabitation premise with a newly declared constant.
(= (gslt:formal-use $name $term)
   (case $term
     ((((Free $_) $name) True)
      ($other (if (== (get-metatype $term) Expression)
                  (gslt:formal-use-in $name (gslt:tuple-list $term))
                  False)))))
(= (gslt:formal-use-in $name LNil) False)
(= (gslt:formal-use-in $name (LCons $x $xs))
   (if (gslt:formal-use $name $x) True (gslt:formal-use-in $name $xs)))

(= (gslt:present-formals LNil $terms) LNil)
(= (gslt:present-formals (LCons $name $rest) $terms)
   (let $tail (gslt:present-formals $rest $terms)
     (if (gslt:formal-use $name $terms) (LCons $name $tail) $tail)))

; The rest of a collection is found where the program declares the collection.
(= (gslt:rule-operands $map $label $declared $a $b $witness $actual-left $actual-right $ambient $profile)
   (let* (($formals (gslt:present-formals $declared ($a $b $witness)))
          ($variables (gslt:equation-variables $formals 0))
          ($patterns (gslt:equation-pattern (gslt:scope-zip $formals $variables) $ambient 0 (pair $a $b)))
          ($pattern (gslt:equation-pattern-lambdas $patterns $ambient))
          ($actual (gslt:proof-lambdas (pair $actual-left $actual-right) $ambient))
          ($ports (form (LCons (token "arguments") $variables)))
          ($collections (gslt:get-or (gslt:lookup-type (gslt:interp-collections $map) receiving-collections) ""))
          ($matcher (gslt:format "(step one)\n(native-binder lam)\n{}\n(operands {})\n(transform Boundary (take (operands {})) (make (answer {})))\n"
                      $collections (repr $actual) (gslt:transform-text $pattern) (gslt:transform-text $ports))))
     (case (stage:answer $matcher $profile)
       (((Found $tuple $_ $work)
         (Ok (Operands $formals (gslt:receipt-fields arguments $tuple))))
        ((Exhausted $_1) (gslt:bad "the receiving operands do not instantiate the rule image" $label))
        ($other (TransportPending rule-image-operands $label))))))

(= (gslt:instantiate-rule-witness $map $label $declared $a $b $witness $actual-left $actual-right $ambient $profile)
   (case (gslt:rule-operands $map $label $declared $a $b $witness $actual-left $actual-right $ambient $profile)
     (((Ok (Operands $formals $values))
       ; Reduce object applications in their own scopes. An
       ; ordinary judgment can read a singleton tuple such as
       ; the root address (at) as a symbol. Keep the proof syntax.
       (classes:applications
         (gslt:equation-substitution (gslt:scope-zip $formals $values) $ambient 0 $witness) $profile))
      ($bad $bad))))

; The frame law along a child path. The operands are those of the whole
; boundary, except the premise endpoints, which follow the child's path
; one step at a time; each step discharges the law's premise.
(= (gslt:instantiate-rule-image $map $frames
     (RuleChain (RuleImage $label $formals (prove $sort $a $op $b $witness)) $ends $child $depth)
     $actual-left $actual-right $ambient $profile)
   (if (== $depth $ambient)
       (case (gslt:rule-operands $map $label $formals $a $b $witness $actual-left $actual-right $ambient $profile)
         (((Ok (Operands $present $values))
           (case (gslt:rule-sorts $map $frames)
             (((some $sorts)
               (case (gslt:frame-chain $map $ends $child $sorts $profile)
                 (((Ok $steps)
                   (gslt:chain-witness (prove $sort $a $op $b $witness) $present $values $ends $steps
                     $sorts $ambient $profile LNil))
                  ($bad $bad))))
              (none (TransportPending frame-domains $label)))))
          ($bad $bad)))
       (TransportPending guarded-scope-mapping $label)))

(= (gslt:chain-operands LNil LNil $p $from $q $to) LNil)
(= (gslt:chain-operands (LCons $name $names) (LCons $value $values) $p $from $q $to)
   (LCons (if (== $name $p) $from (if (== $name $q) $to $value))
     (gslt:chain-operands $names $values $p $from $q $to)))

; Under a binding field the two formal operands are abstractions.
; Close the proof once over that field and then over the caller.
(= (gslt:frame-step $ends $from $to $proof $sorts)
   (case $ends
     (((ScopedEnds $slots $domain)
       (FrameStep $slots (lam $from) (lam $to)
         (gslt:close-premise $sorts (scope (sorts $domain) (lam $proof)))))
      ($slots (FrameStep $slots $from $to (gslt:close-premise $sorts $proof))))))

(= (gslt:chain-arguments $formals $values (Ends $p $q) $from $to $ambient)
   (gslt:scope-zip $formals (gslt:chain-operands $formals $values
     $p (gslt:proof-lambdas $from $ambient) $q (gslt:proof-lambdas $to $ambient))))

(= (gslt:chain-witness $claim $formals $values $ends LNil $sorts $ambient $profile $done)
   (Ok (gslt:tagged witness $done)))
(= (gslt:chain-witness $claim $formals $values $ends (LCons $step $rest)
     $sorts $ambient $profile $done)
   (let* (((Pair $x $y) (case $step
                         (((step $_ $x $y $_2) (Pair $x $y))
                          ((prove $_3 $x $_4 $y $_5) (Pair $x $y)))))
          ((FrameStep $slots $from $to $given) (gslt:frame-step $ends $x $y $step $sorts))
          ($args (gslt:chain-arguments $formals $values $slots $from $to $ambient)))
     (case (classes:applications (gslt:equation-substitution $args $ambient 0 $claim) $profile)
       (((Ok $instance)
         (let $piece (case $step
                       (((prove $_6 $_7 = $_8 $_9)
                         (gslt:chain-conversion $claim $formals $values $ends $step $instance $ambient $profile))
                        ($_10 (gslt:chain-use $instance $given $sorts))))
           (case $piece
             (((Ok $more)
               (gslt:chain-witness $claim $formals $values $ends $rest $sorts $ambient $profile
                 (gslt:append $done $more)))
              ($bad $bad)))))
        ($bad $bad)))))

(= (gslt:chain-use (prove $s $left $op $right $body) $given $sorts)
   (case (gslt:open-rule-body (LCons $given LNil) $sorts $op $body)
     (((Ok $open) (Ok (if (== $op ~>*) (gslt:receipt-fields witness $open)
                          (LCons (prove $s $left ~> $right $open) LNil))))
      ($bad $bad))))

; A conversion supplies no firing to discharge a step hypothesis.
; Mark the operand by a fresh index outside its telescope. Reducing
; the same application exposes precisely its sites in the receiving
; context, including occurrences in different binding fields.
(= (gslt:weaken-operands LNil) LNil)
(= (gslt:weaken-operands (LCons $value $rest))
   (LCons (lam $value) (gslt:weaken-operands $rest)))

(= (gslt:chain-conversion (prove $_ $a $_2 $_3 $_4) $formals $values $ends $step
     (prove $sort $left $_5 $right $_6) $ambient $profile)
   (let* (($depth (case $ends (((ScopedEnds $_7 $_8) (+ $ambient 1)) ($_9 $ambient))))
          ($hole (gslt:bound-index-atom $depth))
          ((FrameStep $slots $marker $_10 $_11) (gslt:frame-step $ends $hole $hole $step LNil))
          ($args (gslt:chain-arguments $formals (gslt:weaken-operands $values) $slots $marker $marker (+ $ambient 1))))
     (case (classes:applications (gslt:equation-substitution $args (+ $ambient 1) 0 $a) $profile)
       (((Ok $context)
         (gslt:convert-copies $sort $step $depth $left $right (gslt:equation-hole-paths $context $ambient LNil)
           $ambient))
        ($bad $bad)))))

(= (gslt:convert-copies $sort $step $depth $current $target LNil $ambient)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending conversion-endpoints ($current $target))))
(= (gslt:convert-copies $sort (prove $inner $x = $y $proof) $depth $current $target (LCons $place $rest) $ambient)
   (case (gslt:equation-place $current $place $ambient LNil)
     (((EquationPlace $before $depth $frames)
       (if (gslt:alpha-eq $before $x)
           (let* (($step (prove $inner $x = $y $proof))
                  ($part (gslt:lift-path-segment $frames $place $sort $step))
                  ((prove $_ $_2 = $next $_3) $part))
             (case (gslt:convert-copies $sort $step $depth $next $target $rest $ambient)
               (((Ok $more) (Ok (LCons $part $more))) ($bad $bad))))
           (TransportPending conversion-start $place)))
      ($_4 (TransportPending conversion-scope $place)))))

(= (gslt:replace-equation-port $port $value (LCons $first $rest))
   (if (== $port 0) (LCons $value $rest)
       (LCons $first (gslt:replace-equation-port (- $port 1) $value $rest))))

(= (gslt:equation-place $term $path $depth $frames)
   (gslt:equation-place-in $term $path $depth LNil $frames))
(= (gslt:equation-place-in $term LNil $depth $env $frames)
   (EquationPlace (gslt:close-walked-names $env 0 $term) $depth $frames))
(= (gslt:equation-place-in $term (LCons $port $rest) $depth $env $frames)
   (if (and (== (get-metatype $term) Expression) (== (get-metatype $port) Grounded))
       (let* ((($head $children) (decons-atom $term))
              ($args (gslt:tuple-list $children))
              ($binder (gslt:binder-form $term))
              ($scope (case $binder (((some $_) (+ $depth 1)) (none $depth))))
              ($next-env (case $binder (((some (Binder $_2 $label $_3)) (LCons $label $env)) (none $env)))))
         (case (gslt:nth $args $port)
           (((some $child)
             (gslt:equation-place-in $child $rest $scope $next-env (LCons (EquationFrame $head $args $port) $frames)))
            (none (TransportPending equation-place ($term $port))))))
       (TransportPending equation-place ($term $port))))

(= (gslt:fill-equation-place LNil $term) $term)
(= (gslt:fill-equation-place (LCons (EquationFrame $head $args $port) $rest) $term)
   (gslt:fill-equation-place $rest (gslt:tagged $head (gslt:replace-equation-port $port $term $args))))

; The hole is a bound variable outside the existing scope. Moving or
; duplicating an operand carries its binding through native substitution.
(= (gslt:equation-hole-paths $term $depth $path)
   (if (== $term (gslt:bound-index-atom $depth))
       (LCons (gslt:reverse $path) LNil)
       (if (and (== (get-metatype $term) Expression) (not (== $term ())))
           (let* ((($head $children) (decons-atom $term))
                  ($scope (case (gslt:binder-form $term) (((some $_) (+ $depth 1)) (none $depth)))))
             (gslt:equation-hole-children (gslt:tuple-list $children) $scope $path 0))
           LNil)))

(= (gslt:equation-hole-children LNil $depth $path $port) LNil)
(= (gslt:equation-hole-children (LCons $child $rest) $depth $path $port)
   (gslt:append (gslt:equation-hole-paths $child $depth (LCons $port $path))
     (gslt:equation-hole-children $rest $depth $path (+ $port 1))))

(= (gslt:equation-edge-end (structural $term)) $term)
(= (gslt:equation-edge-end (symmetry $term $edge)) $term)
(= (gslt:equation-edge-end ($direction $label $place $term)) $term)
(= (gslt:equation-edge-end ($direction $label $place $term $premises)) $term)

(= (gslt:reverse-equation-path $start LNil $path) $path)
(= (gslt:reverse-equation-path $start (LCons $edge $rest) $path)
   (let $reverse (case $edge
          (((symmetry $value $forward) $forward)
           ((structural $value) (structural $start))
           ($other (symmetry $start $edge))))
     (gslt:reverse-equation-path (gslt:equation-edge-end $edge) $rest (LCons $reverse $path))))

(= (gslt:lift-equation-address $frames $prefix $address)
   (let $ports (gslt:receipt-fields at $address)
     (case $ports
       (((LCons (in $written) $rest)
         (gslt:image-call-address (LCons (in (gslt:fill-equation-place $frames $written))
           (gslt:append $prefix $rest))))
        ($other (gslt:image-call-address (gslt:append $prefix $ports)))))))
(= (gslt:image-call-address $ports) (gslt:tagged at $ports))

(= (gslt:lift-equation-edge $frames $prefix (structural $value))
   (structural (gslt:fill-equation-place $frames $value)))
(= (gslt:lift-equation-edge $frames $prefix (symmetry $value $edge))
   (symmetry (gslt:fill-equation-place $frames $value) (gslt:lift-equation-edge $frames $prefix $edge)))
(= (gslt:lift-equation-edge $frames $prefix ($action $label $address $value))
   (gslt:lift-equation-move $frames $prefix $action $label $address $value ()))
(= (gslt:lift-equation-edge $frames $prefix ($action $label $address $value $premises))
   (gslt:lift-equation-move $frames $prefix $action $label $address $value (cons-atom $premises ())))

(= (gslt:lift-equation-move $frames $prefix $action $label $address $value $tail)
   (gslt:prepend-field $action (gslt:prepend-field $label
     (gslt:prepend-field (gslt:lift-equation-address $frames $prefix $address)
       (gslt:prepend-field (gslt:fill-equation-place $frames $value) $tail)))))

(= (gslt:lift-equation-path $frames $prefix LNil) LNil)
(= (gslt:lift-equation-path $frames $prefix (LCons $edge $rest))
   (LCons (gslt:lift-equation-edge $frames $prefix $edge) (gslt:lift-equation-path $frames $prefix $rest)))

(= (gslt:fill-equation-image $map $law $back $current $target $ambient LNil $profile)
   (if (gslt:alpha-eq $current $target) (Ok LNil) (TransportPending equation-context ($current $target))))
(= (gslt:fill-equation-image $map $law $back $current $target $ambient (LCons $path $rest) $profile)
   (case (Pair (gslt:equation-place $current $path $ambient LNil) (gslt:equation-place $target $path $ambient LNil))
     (((Pair (EquationPlace $before $depth $frames) (EquationPlace $after $depth $unused))
       (case (gslt:instantiate-rule-image $map $frames $law (if $back $after $before) (if $back $before $after) $depth $profile)
         (((Ok $image)
           (let* (($edges (gslt:receipt-fields witness $image))
                  ($oriented (if $back (gslt:reverse-equation-path $after $edges LNil) $edges))
                  ($tail (gslt:fill-equation-image $map $law $back (gslt:fill-equation-place $frames $after)
                            $target $ambient $rest $profile)))
             (case $tail
               (((Ok $later) (Ok (gslt:append (gslt:lift-equation-path $frames $path $oriented) $later)))
                ($other $other)))))
          ($other $other))))
      ($other (TransportPending equation-context $path)))))

(= (gslt:equation-image-edge $map $law $back $source $before $after $ambient $path $profile)
   (if (gslt:alpha-eq $before $after)
       (Ok LNil)
       (case (gslt:image-places $map $source $ambient $path $profile)
         (((Ok $places) (gslt:fill-equation-image $map $law $back $before $after $ambient $places $profile))
          ($other $other)))))

(= (gslt:image-places $map $source $ambient $path $profile)
   (case (gslt:equation-place $source $path $ambient LNil)
     (((EquationPlace $part $depth $frames)
       (let $context (gslt:fill-equation-place $frames (gslt:bound-index-atom $depth))
         (case (gslt:normalize-equation-term (gslt:stage-image $map $context LNil 0 False) (+ $ambient 1) $profile)
           (((Ok $image) (Ok (gslt:equation-hole-paths $image $ambient LNil)))
            ($other $other)))))
      ($other $other))))

; A single template can serve every site. Otherwise source replay
; selects an element of the ordered family, also for derived proofs.
(= (classes:bundle $label $answer)
   (case $answer
     (((Ok (LCons $a (LCons $b $rest)))
       (Ok (LCons (ReadingImages $label (LCons $a (LCons $b $rest))) LNil)))
      ($_ $answer))))

(= (classes:direct $label $grades LNil) LNil)
(= (classes:direct $label $grades (LCons $name $more))
   (LCons (GuardedImage $label $name $grades (LCons LNil LNil))
     (classes:direct $label $grades $more)))

(= (classes:use $selector $images)
   (case $selector
     (((occurrence $i $name)
       (case (gslt:find-rule-image $name $images)
         (((some (ReadingImages $name $sites)) (gslt:nth $sites $i))
          ($other $other))))
      ($name (case (gslt:find-rule-image $name $images)
               (((some (ReadingImages $_ $_2)) none)
                ($other $other)))))))

(= (gslt:find-rule-image $name (LCons (ReadingImages $label $sites) $rest))
   (if (== $name $label) (some (ReadingImages $label $sites)) (gslt:find-rule-image $name $rest)))
(= (gslt:find-rule-image $name LNil) none)
(= (gslt:find-rule-image $name (RuleImagesWithCitations $rules $citations))
   (gslt:find-rule-image $name $rules))
(= (gslt:find-rule-image $name (LCons (RuleImage $label $parameters $claim) $rest))
   (if (== $name $label) (some (RuleImage $label $parameters $claim)) (gslt:find-rule-image $name $rest)))
(= (gslt:find-rule-image $name (LCons (GuardedImage $label $receiving $grades $places) $rest))
   (if (== $name $label) (some (GuardedImage $label $receiving $grades $places)) (gslt:find-rule-image $name $rest)))
(= (gslt:find-rule-image $name (LCons (ConditionalImage $label $formals $grades $claim) $rest))
   (if (== $name $label) (some (ConditionalImage $label $formals $grades $claim)) (gslt:find-rule-image $name $rest)))

(= (gslt:carry-equation-edge $map $laws $rules $source $before $after $sort $ambient $edge $profile)
   (case $edge
     (((structural $value) (Ok (LCons (structural $after) LNil)))
      ((symmetry $value $body) (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient True $body $profile))
      ($other (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient False $edge $profile)))))

(= (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient $inverse $edge $profile)
   (case $edge
     ((($direction $name $address $value)
       (if (or (== $direction forward) (== $direction reverse))
           (gslt:carry-equation-action $map $laws $rules $source $before $after $sort $ambient $inverse
             (gslt:prepend-field $direction ($name $address $value premises)) $profile)
           (TransportPending rewrite-images $name)))
      (($direction $selector $address $value $premises)
       (case (classes:use $selector $laws)
         (((some (RuleImage $name $params $claim))
           (gslt:equation-image-edge $map (RuleImage $name $params $claim)
             (not (== (== $direction reverse) $inverse))
             $source $before $after $ambient (gslt:context-path $address) $profile))
          ((some (GuardedImage $name $receiving $grades $places))
           (case (gslt:carry-guarded-path $map $laws $rules $receiving $grades $places $direction $inverse $address
                    $source $before $after $sort $sort $ambient $premises $profile)
             (((Ok $segments)
               (let (PathActions $count $edges) (gslt:path-actions $segments) (Ok $edges)))
              ($bad $bad))))
          ((some (ConditionalImage $name $formals $grades $claim))
           (case (gslt:conditional-use $map $laws $rules (ConditionalImage $name $formals $grades $claim)
                    $source $address $ambient $premises $profile)
             (((Ok $image)
               (gslt:equation-image-edge $map $image (not (== (== $direction reverse) $inverse))
                 $source $before $after $ambient (gslt:context-path $address) $profile))
              ($bad $bad))))
          (none (TransportPending equation-declaration $selector))
          ($other (TransportPending equation-premises $selector)))))
      ($other (TransportPending equation-premises $edge)))))

(= (gslt:carry-equation-path $map $laws $rules $source $mapped $sort $ambient LNil $profile) (Ok LNil))
(= (gslt:carry-equation-path $map $laws $rules $source $mapped $sort $ambient (LCons $edge $rest) $profile)
   (let $target (gslt:equation-edge-end $edge)
     (case (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)
       (((Ok $after)
         (case (gslt:carry-equation-edge $map $laws $rules $source $mapped $after $sort $ambient $edge $profile)
           (((Ok $prefix)
             (case (gslt:carry-equation-path $map $laws $rules $target $after $sort $ambient $rest $profile)
               (((Ok $tail) (Ok (gslt:append $prefix $tail))) ($other $other))))
            ($other $other))))
        ($other $other)))))

(= (gslt:map-equation-claim $map $laws $rules $ambient $claim $profile)
   (case $claim
     (((scope $sorts $body)
       (case (gslt:map-equation-claim $map $laws $rules $ambient $body $profile)
         (((Ok $image) (Ok (scope (gslt:stage-sort $map $sorts) $image))) ($other $other))))
      ((prove $sort $source = $target $witness)
       (let* (($type (gslt:stage-sort $map $sort))
              ($before (gslt:normalize-equation-term (gslt:stage-image $map $source LNil 0 False) $ambient $profile))
              ($after (gslt:normalize-equation-term (gslt:stage-image $map $target LNil 0 False) $ambient $profile)))
         (case (Pair $before $after)
           (((Pair (Ok $a) (Ok $b))
             (case (gslt:carry-equation-path $map $laws $rules $source $a $type $ambient (gslt:receipt-fields witness $witness) $profile)
               (((Ok $steps) (Ok (prove $type $a = $b (gslt:tagged witness $steps))))
                ($other $other))))
            ($other (TransportPending equation-endpoints $other))))))
      ($other
       (case (gslt:binder-form $claim)
         (((some (Binder $head $label $body))
           (case (gslt:map-equation-claim $map $laws $rules (+ $ambient 1) $body $profile)
             (((Ok $image) (Ok (gslt:rebind $head $image))) ($bad $bad))))
          (none (TransportPending equation-claim $claim))))))))

; A fact in a rule image is an instantiated tuple. Normalize port
; applications before giving it to Transform's proof checker.
(= (gslt:map-query-reply $map $binders $fact $profile)
   (let $reply (gslt:stage-citation $map $fact $binders)
     (case (gslt:bad-in $reply)
       (((some $bad) $bad)
        (none (classes:applications $reply $profile))))))

; A presented fact supplies one checked equality for every field in
; declaration order. Interpret these proofs first, even for an input
; not used by any receiving field.
(= (gslt:query-equalities $map $laws $rules $depth LNil $profile) (Ok LNil))
(= (gslt:query-equalities $map $laws $rules $depth (LCons $proof $more) $profile)
   (case (gslt:map-equation-claim $map $laws $rules $depth $proof $profile)
     (((Ok $first)
       (case (gslt:query-equalities $map $laws $rules $depth $more $profile)
         (((Ok $tail) (Ok (LCons $first $tail))) ($bad $bad))))
      ($bad $bad))))

; Congruence visits each occurrence of a port in the target template.
; Weaken the proof through the binders crossed on that particular path.
(= (gslt:query-moves $term $proof LNil) (Ok $term LNil))
(= (gslt:query-moves $term $proof (LCons $place $more))
   (case (gslt:equation-place $term $place 0 LNil)
     (((EquationPlace $selected $depth $frames)
       (let (prove $_ $x = $y $witness) (gslt:shift-free $depth 0 $proof)
         (if (gslt:alpha-eq $selected $x)
             (let* (($next (gslt:fill-equation-place $frames $y))
                    ($edges (gslt:receipt-fields witness $witness))
                    ($prefix (gslt:lift-equation-path $frames $place $edges)))
               (case (gslt:query-moves $next $proof $more)
                 (((Ok $end $tail) (Ok $end (gslt:append $prefix $tail))) ($bad $bad))))
             (TransportPending query-occurrence ($place $selected $x)))))
      ($bad $bad))))

(= (gslt:query-at-ports $column $body LNil $index) (Ok $column LNil))
(= (gslt:query-at-ports $column $body (LCons $proof $more) $index)
   (let $places (gslt:equation-hole-paths $body $index LNil)
     (case (gslt:query-moves $column $proof $places)
       (((Ok $next $prefix)
         (case (gslt:query-at-ports $next $body $more (- $index 1))
           (((Ok $last $tail) (Ok $last (gslt:append $prefix $tail))) ($bad $bad))))
        ($bad $bad)))))

(= (gslt:query-columns $names $proofs LNil LNil LNil) (Ok LNil))
(= (gslt:query-columns $names $proofs (LCons $field $more) (LCons $sort $types) (LCons $x $values))
   (case (gslt:render-template object $names $field)
     (((DerivedTemplate $n $template)
       (case (gslt:strip-equation-lambdas $template $n)
         (((Ok $body)
           (case (gslt:query-at-ports $x $body $proofs (- $n 1))
             (((Ok $y $edges)
               (let $proof (prove $sort $x = $y (gslt:tagged witness $edges))
                 (case (gslt:query-columns $names $proofs $more $types $values)
                   (((Ok $tail) (Ok (LCons $proof $tail))) ($bad $bad)))))
              ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))

; Check independently that lifting at the selected occurrences reached
; the image of the supplied presentations, even if a template erases a
; column or beta reduction changes the shape in which it was written.
(= (gslt:query-ends LNil) LNil)
(= (gslt:query-ends (LCons (prove $_ $_2 = $end $_3) $more))
   (LCons $end (gslt:query-ends $more)))

; Native field equalities have a single fixed sort. If changing an
; earlier field moves a later field into a different fiber, a proof
; relating the two indices does not by itself transport that field.
(= (gslt:conversion-sorts $map $name $sorts $values $proofs $profile)
   (case (gslt:lookup-type (gslt:interp-collections $map) (QueryTypes $name))
     (((some (Telescopes $_ (PortTelescope LNil $_2))) (Ok $proofs))
      ((some (Telescopes $_3 $target))
       (case (gslt:table-shape $target $values $profile)
         (((Ok $after)
           (if (gslt:alpha-eq $sorts $after)
               (Ok $proofs)
               (TransportPending query-index-conversion
                 ((gslt:edit-judgment-name $map $name) $sorts $after))))
          ($bad $bad))))
      (none (TransportPending provider-telescope $name)))))

; Native presentations close each equality over the caller telescope.
; Work on all fields in that same scope. A binder introduced by a port
; template is additional to the caller, even for an unused conversion.
(= (gslt:open-conversions $domains $arity LNil) (Ok LNil))
(= (gslt:open-conversions $domains $arity (LCons $proof $more))
   (let $one (case $proof
          (((scope $sorts $body)
            (if (gslt:alpha-eq $sorts $domains)
                (gslt:strip-equation-lambdas $body $arity)
                (TransportPending query-domain $sorts)))
           ($_ (TransportPending query-domain $proof))))
     (case $one
       (((Ok $plain)
         (case (gslt:open-conversions $domains $arity $more)
           (((Ok $tail) (Ok (LCons $plain $tail))) ($bad $bad))))
        ($bad $bad)))))

(= (gslt:close-conversions $domains $arity LNil) LNil)
(= (gslt:close-conversions $domains $arity (LCons $proof $more))
   (LCons (scope $domains (gslt:proof-lambdas $proof $arity))
          (gslt:close-conversions $domains $arity $more)))

(= (gslt:converted-fields $map $name $sorts $tuple $proofs $profile)
   (case $proofs
     (((LCons (scope $domains $_) $_2)
       (let $arity (gslt:length (gslt:receipt-fields sorts $domains))
         (case (gslt:open-conversions $domains $arity $proofs)
           (((Ok $opened)
             (case (gslt:project-conversions $map $name $sorts $tuple $opened $profile)
               (((Ok $mapped) (Ok (gslt:close-conversions $domains $arity $mapped)))
                ($bad $bad))))
            ($bad $bad)))))
      ($_3 (gslt:project-conversions $map $name $sorts $tuple $proofs $profile)))))

(= (gslt:project-conversions $map $name $sorts $tuple $proofs $profile)
   (let $image (gslt:judgment-image $map $name)
     (case $image
       (((PortImage $_ $names $fields $_2 $_3)
         (case (gslt:query-columns $names $proofs $fields
                 (gslt:receipt-fields sorts $sorts) (gslt:receipt-fields tuple $tuple))
           (((Ok $images)
             (let $last (gslt:render-image-fields $image (gslt:query-ends $proofs))
               (case (classes:applications $last $profile)
                 (((Ok $expected)
                   (if (gslt:alpha-eq (gslt:query-ends $images) $expected)
                       (gslt:conversion-sorts $map $name $sorts $expected $images $profile)
                       (TransportPending query-presentations $expected)))
                  ($bad $bad)))))
            ($bad $bad))))
        ($_4 (Ok $proofs))))))

(= (gslt:converted-reply $map $name (fact $head $sorts $tuple) $proofs $profile)
   (case (gslt:converted-fields $map $name $sorts $tuple $proofs $profile)
     (((Ok $images) (Ok (gslt:prepend-field presented-fact
        (gslt:tagged (fact $head $sorts $tuple) $images))))
      ($bad $bad))))

(= (gslt:map-presented-query $map $laws $rules $binders $parts $profile)
   (let (LCons (fact $name $sorts $tuple) $claims) (gslt:tuple-list $parts)
     (case (gslt:map-query-reply $map $binders (fact $name $sorts $tuple) $profile)
       (((Ok $fact)
         (case (gslt:query-equalities $map $laws $rules (gslt:length $binders) $claims $profile)
           (((Ok $proofs) (gslt:converted-reply $map $name $fact $proofs $profile)) ($bad $bad))))
        ($bad $bad)))))

; Read proof syntax as data. A reverse equation edge has the same
; spelling as a list operation in the host language.
(: gslt:transport-theory-computation (-> %Undefined% Atom %Undefined% %Undefined%))
(= (gslt:transport-theory-computation $map $claim $profile)
   (gslt:transport-theory-computation-in $map $claim relations relations $profile))
(: gslt:transport-theory-computation-in (-> %Undefined% Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (gslt:transport-theory-computation-in $map $claim $source-relations $target-relations $profile)
   (let $body (gslt:computation-input $claim)
     (gslt:transport-computation-in equation $map $body $source-relations $target-relations $profile)))

; A computed judgment's declaration supplies its mode and producer site.
; Temporary observer rules can move the producer without moving the mode.
(= (gslt:computation-modes LNil $mode $site)
   (LCons (ComputationMode BuiltinProof $mode $site exact) LNil))
(= (gslt:computation-modes (LCons (JudgmentPorts $name $types $in $out $kind) $rest) $mode $site)
   (if (== $kind ordinary)
       (gslt:computation-modes $rest (+ $mode 1) $site)
       (LCons (ComputationMode $name $mode $site $kind)
          (gslt:computation-modes $rest (+ $mode 1) (+ $site 1)))))

(= (gslt:computation-mode LNil $index) none)
(= (gslt:computation-mode (LCons (ComputationMode $name $mode $site $kind) $rest) $index)
   (if (== $index $mode) (some (ComputationMode $name $mode $site $kind))
       (gslt:computation-mode $rest $index)))

(= (gslt:computation-named LNil $label) none)
(= (gslt:computation-named (LCons (ComputationMode $name $mode $site $kind) $rest) $label)
   (if (== $label $name) (some (ComputationMode $name $mode $site $kind))
       (gslt:computation-named $rest $label)))

(= (gslt:computation-arguments $bindings LNil) (Ok LNil))
(= (gslt:computation-arguments $bindings (LCons $name $rest))
   (case (gslt:lookup-type $bindings $name)
     (((some $term)
       (case (gslt:computation-arguments $bindings $rest)
         (((Ok $args) (Ok (LCons $term $args))) ($bad $bad))))
      (none (gslt:bad "the receiving context lacks a name in the checked computation" $name)))))

(= (gslt:apply-computation $openings $bindings $proof $profile)
   (case $proof
     (((ComputationReading $definitions $root)
       (case (gslt:apply-computation $openings $bindings $root $profile)
         (((Ok $instance) (Ok (gslt:bind-proof-reading $definitions $instance))) ($bad $bad))))
      ($plain
       (case (gslt:computation-arguments $bindings (gslt:receipt-fields openings $openings))
         (((Ok $args)
           (case $plain
             (((scope $sorts $closure)
               (gslt:evaluate-proof-application $plain $closure (gslt:list-to-tuple $args) $profile))
              ($other (if (== $args LNil) (Ok $plain)
                         (gslt:bad "the computation lacks its binding scope" $openings))))))
          ($bad $bad)))))))

; The receiving sequent determines the boundary of this relative witness.
; Native replay closes it over the names that the endpoints actually use.
(= (gslt:computed-instance $frames (ComputationMode $name $mode $site $kind)
     (prove $sort $a $op $b $witness) $context)
   (let* (($direction (view:wrap $frames $op $op))
          (($in $out) (if (== $kind exact) ((arguments $sort $a $direction $b) arguments)
                         ((arguments $a) (arguments $b))))
          ($prepared (if (== (car-atom $witness) @apply) $witness
                         (let $edges (gslt:receipt-fields witness $witness)
                           (gslt:tagged witness (if (== $op ~>*)
                             (gslt:lift-path-segments LNil LNil $sort $edges)
                             (gslt:lift-equation-path LNil LNil $edges)))))))
     (computed (sequent $mode $in $out $context) $site
       (if (and (== $frames compatible) (== $op ~>*)) (view:witness write $prepared) $prepared))))
