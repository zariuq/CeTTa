; ---- names below binders ----
; A name that a clause does not declare may mention the binders that stand around it. In
;   Comm: for(y <- x) p | x!(q) ~> ?p[@q];      Abs: if s = t then \x. s = \x. t;
; p is a process in which y can occur, and s and t are terms in which x can occur. That is so in equations, rewrites and
; inferences alike. If a name stands below different binders, the shallowest of its places decides (place:decisive): in
;   Gen: p -> (all x. p);
; p stands also outside of x and does not mention it. The answer of a condition is a place too. A condition is asked below
; the binders that its inputs mention, here for a new x: s = t. If it names the binder itself, inside(x, a), it is asked
; below this one. A name with a declaration has the sort that is declared. In the conclusion a name is either bound or not:
;   Let: v <- (let a e b). k -> u <- a. ?k[v];
; would find any v, and is refused.
;
; The compiler reads this in rewrites (gslt/binding/sites.metta). An inference is written out here in full: names with
; their arguments, ?p[x], and conditions below their binders, (opening NAME SORT PREMISES). The sort of such a binder is
; found with those of the names: until then it is (scheme:undeclared K), K a number for each binder of the inference.

; (Ok INFERENCE) or what is wrong. CONSTANTS are no names. KNOWN names have sorts that were found before.
(= (below:inference $judgments $constants $known $inference)
   (let* (((dinference $name $context $premises $goal) $inference)
          ($bound (gslt:dedup (place:binder-names (below:patterns (LCons $goal LNil))))))
     (if (if (== $bound LNil) (not (below:binds $premises)) False) (Ok $inference)
         (let* (($names (gslt:append (undeclared:names $constants $inference) (gslt:context-names $known))) ($ends (below:patterns (LCons $goal LNil)))
                ($free (gslt:names-list $ends)) ($named (below:kept $bound $names)) ($outside (below:kept $named $free)))
           (if (== $names LNil) (Ok $inference)
               (if (== $outside LNil)
                   (below:written-out (below:clause $judgments $names $named) (below:only $names (below:places-in LNil $ends)) $inference)
                   (gslt:bad "a name is bound in the conclusion and stands outside of its binder, too" ($name (gslt:at $outside 0)))))))))
; How many binders a name of the inference mentions
(= (below:how-many $judgments $constants $known (dinference $label $context $premises $goal) $name)
   (let* (($inference (dinference $label $context $premises $goal)) ($ends (below:patterns (LCons $goal LNil)))
          ($names (gslt:append (undeclared:names $constants $inference) (gslt:context-names $known)))
          ($bound (gslt:dedup (place:binder-names $ends))) ($mentions (gslt:filter-out (below:kept $bound $names) (gslt:names-list $ends)))
          ($places (below:only $names (below:places-in LNil $ends))) ($clause (below:clause $judgments $names $mentions)))
     (gslt:length (below:mentions (below:settled $clause $places $premises) $name))))
; Whether there is a binder around some place of these premises
(= (below:binds LNil) False)
(= (below:binds (LCons $premise $premises))
   (case $premise
     (((opening $x $type $body) True)
      ((assuming $fact $body2) (if (below:binds (LCons $fact $body2)) True (below:binds $premises)))
      ($asked (if (below:some-body (below:ends-of $asked)) True (below:binds $premises))))))
(= (below:ends-of $premise)
   (case $premise
     (((judgment $head $arguments) $arguments) ((absent (judgment $head2 $arguments2)) $arguments2)
      ((onceof (judgment $head3 $arguments3)) $arguments3) ((collecting $xs $x (judgment $head4 $arguments4)) $arguments4)
      ((proving $sign $a $b $left $right) (LCons $left (LCons $right LNil))) ($other LNil))))
(= (below:some-body LNil) False)
(= (below:some-body (LCons $pattern $patterns)) (if (below:has-place-below (gslt:sites support LNil LNil $pattern)) True (below:some-body $patterns)))
(= (below:has-place-below LNil) False)
(= (below:has-place-below (LCons (site $x $kind $path $labels) $sites)) (if (== $labels LNil) (below:has-place-below $sites) True))
(= (below:kept LNil $names) LNil)
(= (below:kept (LCons $x $xs) $names) (let $rest (below:kept $xs $names) (if (gslt:member $x $names) (LCons $x $rest) $rest)))
(= (below:patterns LNil) LNil)
(= (below:patterns (LCons $premise $premises))
   (let $rest (below:patterns $premises)
     (case $premise
       (((judgment $head $arguments) (gslt:append $arguments $rest))
        ((absent $call) (below:patterns (LCons $call $premises)))
        ((onceof $call2) (below:patterns (LCons $call2 $premises)))
        ((collecting $xs $x $call3) (below:patterns (LCons $call3 $premises)))
        ($other $rest)))))

; ---- places ----
; (place:at NAME SLOTS ROLE) for each place of a name without arguments of its own. SCOPE holds the binders around the whole.
(= (below:places-in $scope LNil) LNil)
(= (below:places-in $scope (LCons $pattern $patterns))
   (gslt:append (below:at-sites $scope (gslt:sites support (place:labels $scope) LNil $pattern)) (below:places-in $scope $patterns)))
(= (below:at-sites $scope LNil) LNil)
(= (below:at-sites $scope (LCons (site $x $kind $path $labels) $sites))
   (let $rest (below:at-sites $scope $sites)
     (if (== (Key $kind) (Key explicit)) $rest (LCons (place:at $x (place:slots here $path 0 $labels) answer) $rest))))
(= (below:only $names LNil) LNil)
(= (below:only $names (LCons (place:at $x $slots $role) $places))
   (let $rest (below:only $names $places) (if (gslt:member $x $names) (LCons (place:at $x $slots $role) $rest) $rest)))
; The binders that a name mentions, the innermost first, LNil for a name without a place
(= (below:mentions $seen $x) (gslt:get-or (place:decisive LNil $x $seen) LNil))

; ---- where the conditions are asked ----
; What a condition finds has its place below the binders at which it is asked. So the conditions are asked one after another,
; each of them when the names at its inputs are known: from the conclusion, or because another one has found them. In
;   if finds(s, t), finds(t, s) then good(\x. s);
; s is known from the conclusion, and t is found below x. A name that nothing finds stands outside of all binders. A name can
; turn out to stand higher than it did where a condition has asked with it. Then all of them are asked again with this place.
(= (below:settled $clause $known $premises)
   (let (below:found $seen $higher) (below:ask-all $clause $known (below:questions LNil $premises LNil))
     (if (== $higher none) $seen (below:settled $clause (gslt:append $known (LCons $higher LNil)) $premises))))
; (below:question SCOPE PREMISE) for each condition, with the binders around it
(= (below:questions $scope LNil $rest) $rest)
(= (below:questions $scope (LCons $premise $premises) $rest)
   (let $others (below:questions $scope $premises $rest)
     (case $premise
       (((opening $x $type $body) (below:questions (LCons (place:slot (some $x) here) $scope) $body $others))
        ($asked (LCons (below:question $scope $asked) $others))))))
; (below:found PLACES HIGHER): the places of all names, and one that stands higher than before, if there is one
(= (below:ask-all $clause $seen LNil) (below:found $seen none))
(= (below:ask-all $clause $seen (LCons $question $questions))
   (let* (((below:clause $judgments $names $mentions) $clause)
          ((below:next (below:question $scope $premise) $others) (below:first-known $clause $seen (LCons $question $questions)))
          ($inputs (below:inputs $clause $premise)) ($now (gslt:append $seen (below:unknown $clause $seen $inputs)))
          ($within (gslt:append (below:binders-for $clause $now $scope $inputs) $scope))
          ($found (below:only $names (below:places-in $within (below:outputs $clause $premise)))) ($higher (below:higher $now $found)))
     (if (== $higher none)
         (below:ask-all $clause (gslt:append $now $found)
           (case $premise (((assuming $fact $body) (below:questions $within $body $others)) ($plain $others))))
         (below:found $now $higher))))
; The first question of which all names are known, or else the first one
(= (below:first-known $clause $seen $questions)
   (case (below:ready $clause $seen $questions) ((none (let (LCons $first $others) $questions (below:next $first $others))) ($next $next))))
(= (below:ready $clause $seen LNil) none)
(= (below:ready $clause $seen (LCons (below:question $scope $premise) $questions))
   (if (== (below:unknown $clause $seen (below:inputs $clause $premise)) LNil) (below:next (below:question $scope $premise) $questions)
       (case (below:ready $clause $seen $questions)
         ((none none) ((below:next $found $others) (below:next $found (LCons (below:question $scope $premise) $others)))))))
; A place outside of all binders for each name of these inputs that has none
(= (below:unknown (below:clause $judgments $names $mentions) $seen $inputs)
   (below:without-place $mentions $seen (below:only $names (below:places-in LNil $inputs))))
(= (below:without-place $mentions $seen LNil) LNil)
(= (below:without-place $mentions $seen (LCons (place:at $x $slots $role) $places))
   (let $rest (below:without-place $mentions $seen $places)
     (if (or (gslt:member $x $mentions) (not (== (place:decisive LNil $x $seen) none))) $rest (LCons (place:at $x LNil answer) $rest))))
(= (below:higher $seen LNil) none)
(= (below:higher $seen (LCons (place:at $x $slots $role) $places))
   (case (place:decisive LNil $x $seen)
     (((some $known) (if (< (gslt:length $slots) (gslt:length $known)) (place:at $x $slots $role) (below:higher $seen $places)))
      (none (below:higher $seen $places)))))

; ---- the conditions ----
(= (below:written-out $clause $goal-places (dinference $name $context $premises $goal))
   (let* (($seen (below:settled $clause $goal-places $premises))
          ((below:read $asked $next) (below:premises $clause $seen LNil 0 $premises))
          ((below:read $told $last) (below:premise-at $clause $seen LNil LNil $next $goal)))
     (case (gslt:bad-in ($asked $told))
       (((some (gslt:bad $why $detail)) (gslt:bad $why ($name $detail)))
        (none (Ok (dinference $name $context $asked $told)))))))
; (below:read PREMISES NEXT): the conditions written out, and the next number of a binder
(= (below:premises $clause $seen $scope $n LNil) (below:read LNil $n))
(= (below:premises $clause $seen $scope $n (LCons $premise $premises))
   (let* (((below:read $first $m) (below:premise $clause $seen $scope $n $premise)) ((below:read $others $k) (below:premises $clause $seen $scope $m $premises)))
     (below:read (LCons $first $others) $k)))
(= (below:premise $clause $seen $scope $n $premise)
   (case $premise
     (((opening $x $type $body)
       (let (below:read $inside $m) (below:premises $clause $seen (LCons (place:slot (some $x) here) $scope) $n $body)
         (below:read (opening $x $type $inside) $m)))
      ($asked
       (let* (($new (below:binders-for $clause $seen $scope (below:inputs $clause $asked))) ($within (gslt:append $new $scope))
              ((below:read $written $m) (below:premise-at $clause $seen $new $scope (+ $n (gslt:length $new)) $asked)))
         (below:read (below:opened $new $n $written) $m))))))
; The outermost binder has the first number.
(= (below:opened $new $n $premise) (below:open-each (gslt:reverse $new) $n $premise))
(= (below:open-each LNil $n $premise) $premise)
(= (below:open-each (LCons (place:slot (some $x) $at) $new) $n $premise)
   (let $inside (below:open-each $new (+ $n 1) $premise) (opening $x (scheme:undeclared $n) (LCons $inside LNil))))

; What a condition asks with, and what it finds
(= (below:inputs (below:clause $judgments $names $mentions) $premise)
   (case $premise
     (((judgment $head $arguments) (gslt:take (below:count $judgments $head $arguments) $arguments))
      ((absent (judgment $head2 $arguments2)) $arguments2)
      ((onceof (judgment $head4 $arguments4)) (gslt:take (below:count $judgments $head4 $arguments4) $arguments4))
      ((collecting $xs $x (judgment $head5 $arguments5)) (gslt:take (below:count $judgments $head5 $arguments5) $arguments5))
      ((assuming (judgment $head3 $arguments3) $body) $arguments3)
      ((proving $sign $a $b $left $right) (if (or (== $sign "~>") (== $sign "~>*")) (LCons $left LNil) (LCons $left (LCons $right LNil))))
      ($other LNil))))
(= (below:outputs (below:clause $judgments $names $mentions) $premise)
   (case $premise
     (((judgment $head $arguments) (below:after (below:count $judgments $head $arguments) $arguments))
      ((onceof (judgment $head2 $arguments2)) (below:after (below:count $judgments $head2 $arguments2) $arguments2))
      ((collecting $xs $x $call) (LCons (fvar $xs) LNil))
      ((proving $sign $a $b $left $right) (if (or (== $sign "~>") (== $sign "~>*")) (LCons $right LNil) LNil))
      ($other LNil))))
(= (below:after $count LNil) LNil)
(= (below:after $count (LCons $x $xs)) (if (> $count 0) (below:after (- $count 1) $xs) (LCons $x $xs)))
(= (below:count $judgments $head $arguments)
   (case (gslt:lookup-type $judgments $head) (((some $inputs) $inputs) (none (gslt:length $arguments)))))

; The binders that are missing at the inputs, the innermost first: those of the names there, and the ones that they name
(= (below:binders-for $clause $seen $scope $inputs)
   (let (below:clause $judgments $names $mentions) $clause
     (below:missing $names $mentions $seen $scope LNil (below:places-in $scope $inputs))))
(= (below:missing $names $mentions $seen $scope $new LNil) $new)
(= (below:missing $names $mentions $seen $scope $new (LCons (place:at $x $slots $role) $places))
   (below:missing $names $mentions $seen $scope
     (if (gslt:member $x $mentions) (if (below:has-label (some $x) (gslt:append $slots $new)) $new (LCons (place:slot (some $x) here) $new))
         (if (gslt:member $x $names)
             (let $needed (below:mentions $seen $x)
               (if (== (gslt:arguments-at LNil $x (place:labels $needed) (place:labels (below:with-new $slots $new $scope))) none)
                   (gslt:append (below:not-there $needed (gslt:append $slots $new)) $new) $new))
             $new))
     $places))
; SLOTS end with those of SCOPE. The new binders stand between them and the scope.
(= (below:with-new $slots $new $scope)
   (let $own (gslt:take (- (gslt:length $slots) (gslt:length $scope)) $slots) (gslt:append $own (gslt:append $new $scope))))
(= (below:has-label $label LNil) False)
(= (below:has-label $label (LCons (place:slot $other $at) $slots)) (if (== (Key $label) (Key $other)) True (below:has-label $label $slots)))
(= (below:not-there LNil $slots) LNil)
(= (below:not-there (LCons (place:slot $label $at) $needed) $slots)
   (let $rest (below:not-there $needed $slots)
     (if (or (== (Key $label) (Key none)) (below:has-label $label $slots)) $rest (LCons (place:slot $label here) $rest))))

; ---- writing out ----
; A judgment below the new binders and those of the scope
(= (below:without-local $x (below:clause $judgments $names $mentions))
   (below:clause $judgments (gslt:drop-name $x $names) (gslt:drop-name $x $mentions)))
(= (below:premise-at $clause $seen $new $scope $n $premise)
   (let* (($edit (below:edit $clause $seen $new (gslt:length $scope))) ($within (gslt:append $new $scope)))
     (case $premise
       (((judgment $head $arguments) (below:read (judgment $head (below:each $edit $within $arguments)) $n))
        ((absent (judgment $head2 $arguments2)) (below:read (absent (judgment $head2 (below:each $edit $within $arguments2))) $n))
        ((onceof (judgment $head4 $arguments4)) (below:read (onceof (judgment $head4 (below:each $edit $within $arguments4))) $n))
        ((collecting $xs $x (judgment $head5 $arguments5))
         (let $inner-edit (below:edit (below:without-local $x $clause) $seen $new (gslt:length $scope))
           (below:read (collecting $xs $x (judgment $head5 (below:each $inner-edit $within $arguments5))) $n)))
        ((proving $sign $a $b $left $right)
         (below:read (proving $sign $a $b (below:term $edit (place:labels $within) 0 $left) (below:term $edit (place:labels $within) 0 $right)) $n))
        ((assuming (judgment $head3 $arguments3) $body)
         (let (below:read $inside $m) (below:premises $clause $seen $within $n (below:moved-each (gslt:length $new) (gslt:length $scope) $body))
           (below:read (assuming (judgment $head3 (below:each $edit $within $arguments3)) $inside) $m)))
        ($other (below:read (gslt:bad "a condition that is not read below its binders" $other) $n))))))
(= (below:each $edit $scope LNil) LNil)
(= (below:each $edit $scope (LCons $pattern $patterns)) (LCons (below:term $edit (place:labels $scope) 0 $pattern) (below:each $edit $scope $patterns)))
; LABELS are those of all binders around, the innermost first, and DEPTH how many of them belong to the pattern. A binder of
; the scope is as many places farther away as there are new ones.
(= (below:term $edit $labels $depth $term)
   (case $term
     (((fvar $x) (below:name $edit $labels $x))
      ((bvar $i) (let (below:edit $clause $seen $new $outer) $edit (if (< $i $depth) $term (bvar (+ $i (gslt:length $new))))))
      ((apply invoke (LCons (fvar $f) $arguments)) (apply invoke (LCons (fvar $f) (below:terms $edit $labels $depth $arguments))))
      ((apply open-body (LCons (fvar $f) $arguments)) (apply open-body (LCons (fvar $f) (below:terms $edit $labels $depth $arguments))))
      ((apply $label $arguments2) (apply $label (below:terms $edit $labels $depth $arguments2)))
      ((lambda $hint $body) (lambda $hint (below:term $edit (LCons $hint $labels) (+ $depth 1) $body)))
      ((mlambda $k $hints $body2)
       (let $own (if (== (gslt:length $hints) $k) (gslt:reverse (gslt:somes $hints)) (gslt:replicate $k none LNil))
         (mlambda $k $hints (below:term $edit (gslt:append $own $labels) (+ $depth $k) $body2))))
      ((subst $body3 $value)
       (let $inside (below:term $edit (LCons written $labels) (+ $depth 1) $body3) (subst $inside (below:term $edit $labels $depth $value))))
      ((coll $kind $elements none) (coll $kind (below:terms $edit $labels $depth $elements) none))
      ((coll $kind2 $elements2 (some $rest))
       (if (== (below:name $edit $labels $rest) (fvar $rest)) (coll $kind2 (below:terms $edit $labels $depth $elements2) (some $rest))
           (gslt:bad "the rest of a collection stands only below a binder, and an inference cannot say that it mentions it: declare it, and it does not" $rest)))
      ($other $other))))
(= (below:terms $edit $labels $depth LNil) LNil)
(= (below:terms $edit $labels $depth (LCons $term $terms)) (LCons (below:term $edit $labels $depth $term) (below:terms $edit $labels $depth $terms)))
(= (below:name $edit $labels $x)
   (let (below:edit (below:clause $judgments $names $mentions) $seen $new $outer) $edit
     (if (gslt:member $x $mentions) (case (gslt:index-of (some $x) $labels 0) (((some $i) (bvar $i)) (none (fvar $x))))
         (if (gslt:member $x $names)
             (let $needed (below:mentions $seen $x)
               (if (== $needed LNil) (fvar $x)
                   (case (gslt:arguments-at LNil $x (place:labels $needed) $labels)
                     (((some $arguments) (apply invoke (LCons (fvar $x) (gslt:reverse $arguments))))
                      (none (gslt:bad "a name stands below other binders than elsewhere in the clause" $x))))))
             (fvar $x)))))
; The conditions below an assumption keep their indices for the binders of the scope, and new ones stand between.
(= (below:moved-each $count $outer LNil) LNil)
(= (below:moved-each $count $outer (LCons $premise $premises)) (LCons (below:moved $count $outer 0 $premise) (below:moved-each $count $outer $premises)))
(= (below:moved $count $outer $depth $premise)
   (if (== $count 0) $premise
       (case $premise
         (((judgment $head $arguments) (judgment $head (below:shifted-each $count $depth $arguments)))
          ((absent $call) (absent (below:moved $count $outer $depth $call)))
          ((onceof $call2) (onceof (below:moved $count $outer $depth $call2)))
          ((collecting $xs $x $call3) (collecting $xs $x (below:moved $count $outer $depth $call3)))
          ((proving $sign $a $b $left $right) (proving $sign $a $b (below:shifted $count $depth $left) (below:shifted $count $depth $right)))
          ((opening $x $type $body) (opening $x $type (below:moved-all $count $outer (+ $depth 1) $body)))
          ((assuming $fact $body2) (assuming (below:moved $count $outer $depth $fact) (below:moved-all $count $outer $depth $body2)))
          ($other $other)))))
(= (below:moved-all $count $outer $depth LNil) LNil)
(= (below:moved-all $count $outer $depth (LCons $premise $premises)) (LCons (below:moved $count $outer $depth $premise) (below:moved-all $count $outer $depth $premises)))
(= (below:shifted-each $count $depth LNil) LNil)
(= (below:shifted-each $count $depth (LCons $term $terms)) (LCons (below:shifted $count $depth $term) (below:shifted-each $count $depth $terms)))
(= (below:shifted $count $depth $term)
   (case $term
     (((bvar $i) (if (< $i $depth) $term (bvar (+ $i $count))))
      ((apply $label $arguments) (apply $label (below:shifted-each $count $depth $arguments)))
      ((lambda $hint $body) (lambda $hint (below:shifted $count (+ $depth 1) $body)))
      ((mlambda $k $hints $body2) (mlambda $k $hints (below:shifted $count (+ $depth $k) $body2)))
      ((subst $body3 $value) (subst (below:shifted $count (+ $depth 1) $body3) (below:shifted $count $depth $value)))
      ((coll $kind $elements $rest) (coll $kind (below:shifted-each $count $depth $elements) $rest))
      ($other $other))))
