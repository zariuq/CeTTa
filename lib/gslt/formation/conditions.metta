; ---- conditions that ask a judgment of their own ----
; An inference can say that a judgment has no answer, not J(a, ..), that two terms are equal, [S] a == b, and that they
; are different terms, [S] a /= b. The calculus has such premises. A rewrite or an equation only asks judgments there, so
; each of these conditions asks one more judgment, which has one inference:
;
;   not:J   . x:A, ..  | not J(x, ..) |- not:J(x, ..)    x:A, .. the inputs of J
;   equal:S . x:S, y:S | [S] x == y   |- equal:S(x, y)
;   apart:S . x:S, y:S | [S] x /= y   |- apart:S(x, y)
;
; The reader writes such a condition as a query of (absence J) or of (condition:comparison SIGN S). No name that a
; theory declares has a colon, so nothing else has the names above. In an inference not J(a, ..) is the premise
; (absent CALL), CALL the judgment J with its inputs alone.

; Each of these conditions is a test: it finds no value for a name in it.
(= (condition:is-test $relation)
   (case $relation
     (((absence $judgment) True)
      ((condition:comparison $sign $sort) True)
      ($name (or (str:starts-with $name "not:") (or (str:starts-with $name "equal:") (str:starts-with $name "apart:")))))))
; Whether an item declares such a judgment or is its inference
(= (condition:is-own (item $origin $label $body))
   (case $body
     (((djudgment $name $ports $inputs $observation) (condition:is-test $name))
      ((dinference $asking $context $premises (judgment $head $arguments)) (condition:is-test $head))
      ($other False))))
(= (condition:name $asked)
   (case $asked
     (((absence $judgment) (str:concat "not:" $judgment))
      ((condition:comparison $sign $sort $vars) (str:concat (if (== $sign "=") "equal:" "apart:") (condition:sort-name $vars $sort)))
      ($relation $relation))))
; A sort is written with its head first, and a sort variable as any:S.
(= (condition:sort-name $vars $sort)
   (case $sort
     (((tbase $name) (if (gslt:member $name $vars) (str:concat "any:" $name) $name))
      ((tcoll $kind $element) (condition:sort-names $vars (gslt:collection-type-name $kind) (LCons $element LNil)))
      ((tarrow $domain $result) (condition:sort-names $vars "Arrow" (LCons $domain (LCons $result LNil))))
      ((tmulti $many) (condition:sort-names $vars "Multi" (LCons $many LNil)))
      ((tfamily $head $sorts) (condition:sort-names $vars $head $sorts))
      ($other (gslt:bad "a comparison at a sort of this form" $other)))))
(= (condition:sort-names $vars $head LNil) $head)
(= (condition:sort-names $vars $head (LCons $sort $sorts))
   (condition:sort-names $vars (str:concat $head (str:concat ":" (condition:sort-name $vars $sort))) $sorts))

; ---- what the declarations of a theory say in this way ----
; The judgments that have no answer according to these premises, as calls
(= (condition:absences LNil) LNil)
(= (condition:absences (LCons $premise $rest))
   (let $more (condition:absences $rest)
     (case $premise
       (((absent $call) (LCons $call $more))
        ((query (absence $judgment) $arguments) (LCons (judgment $judgment $arguments) $more))
        ((opening $hint $type $body) (gslt:append (condition:absences $body) $more))
        ((assuming $fact $body2) (gslt:append (condition:absences $body2) $more))
        ((allof $from $member $body3) (gslt:append (condition:absences (LCons $body3 LNil)) $more))
        ($other $more)))))
; The judgments that conditions ask for themselves. A comparison brings the sort variables of its
; declaration in its sort.
(= (condition:asked $vars LNil) LNil)
(= (condition:asked $vars (LCons $premise $rest))
   (let $more (condition:asked $vars $rest)
     (case $premise
       (((query (absence $judgment) $arguments) (LCons (absence $judgment) $more))
        ((query (condition:comparison $sign $sort) $ends) (LCons (condition:compared $vars $sign $sort) $more))
        ((allof $from $member $body) (gslt:append (condition:asked $vars (LCons $body LNil)) $more))
        ($other $more)))))
(= (condition:compared $vars $sign $sort)
   (condition:comparison $sign $sort (gslt:filter-out $vars (gslt:filter-out $vars (gslt:base-sorts $sort)))))
(= (condition:asking $vars LNil) LNil)
(= (condition:asking $vars (LCons $premise $rest)) (LCons (condition:asks $vars $premise) (condition:asking $vars $rest)))
(= (condition:asks $vars $premise)
   (case $premise
     (((query (absence $judgment) $arguments) (query (condition:name (absence $judgment)) $arguments))
      ((query (condition:comparison $sign $sort) $ends) (query (condition:name (condition:compared $vars $sign $sort)) $ends))
      ((allof $from $member $body) (allof $from $member (condition:asks $vars $body)))
      ($other $other))))

; (Parts NAME VARS PREMISES) of a declaration
(= (condition:parts $body)
   (case $body
     (((dinference $name $context $premises $goal) (Parts $name LNil $premises))
      ((dequation (equation $name2 $context2 $premises2 $l2 $r2 $b2)) (Parts $name2 (scheme:binders $body) $premises2))
      ((drewrite (rewrite $name3 $context3 $premises3 $l3 $r3 $b3)) (Parts $name3 (scheme:binders $body) $premises3))
      ($other (Parts none LNil LNil)))))
(= (condition:items LNil) (Asked LNil LNil))
(= (condition:items (LCons (item $origin $label $body) $rest))
   (let* (((Parts $name $vars $premises) (condition:parts $body)) ((Asked $calls $asked) (condition:items $rest)))
     (Asked (gslt:append (condition:absences $premises) $calls) (gslt:append (condition:asked $vars $premises) $asked))))
(= (condition:rewritten LNil) LNil)
(= (condition:rewritten (LCons (item $origin $label $body) $rest))
   (let (Parts $asking $vars $all) (condition:parts $body)
     (LCons (item $origin $label
              (case $body
                (((dequation (equation $name $context $premises $l $r $b))
                  (dequation (equation $name $context (condition:asking $vars $premises) $l $r $b)))
                 ((drewrite (rewrite $name2 $context2 $premises2 $l2 $r2 $b2))
                  (drewrite (rewrite $name2 $context2 (condition:asking $vars $premises2) $l2 $r2 $b2)))
                 ($other $other))))
       (condition:rewritten $rest))))

; ---- what is wrong with it ----
; A declaration of a sort or a judgment, (some ITEM) or none, and the ports of the inputs of a judgment
(= (condition:declaration $kind $name LNil) none)
(= (condition:declaration $kind $name (LCons (item $origin $label $body) $rest))
   (if (== $label (lbl $kind $name)) (some (item $origin $label $body)) (condition:declaration $kind $name $rest)))
(= (condition:first-ports $count (scheme $vars $types)) (scheme $vars (gslt:take $count $types)))
(= (condition:first-ports $count (PortTelescope $names $types))
   (PortTelescope (gslt:take $count $names) (gslt:take $count $types)))

(= (condition:wrong $items LNil) none)
(= (condition:wrong $items (LCons (item $origin $label $body) $rest))
   (let (Parts $name $vars $premises) (condition:parts $body)
     (case (condition:wrong-call $items $name (condition:absences $premises))
       ((none (condition:wrong $items $rest)) ($bad $bad)))))
(= (condition:wrong-call $items $asking LNil) none)
(= (condition:wrong-call $items $asking (LCons $call $calls))
   (case $call
     (((judgment $name $arguments)
       (case (condition:declaration judgment $name $items)
         (((some (item $origin $label (djudgment $j $ports $inputs $observation)))
           (let $given (gslt:length $arguments)
             (if (== $given $inputs) (condition:wrong-call $items $asking $calls)
                 (gslt:bad (if (> $given $inputs) "the outputs of a judgment are left out after not"
                               "a judgment after not needs all its inputs") ($asking $name)))))
          ($none (gslt:bad "not asks an undeclared judgment" ($asking $name))))))
      ($bad $bad))))

; ---- the judgments of their own ----
; They stand before the declarations of the theory, whose last inferences can say what results mean (gslt:last-instance).
(= (condition:judgments $items LNil) LNil)
(= (condition:judgments $items (LCons $asked $more))
   (let $rest (condition:judgments $items $more)
     (case $asked
       (((absence $name)
         (let* (((some (item (origin $instance $kind $known) $label (djudgment $j $ports $inputs $observation)))
                   (condition:declaration judgment $name $items))
                ($first (condition:first-ports $inputs $ports)) ($formals (condition:formals $first)))
           (condition:judgment (origin (absent $instance) judgment $name) (condition:name $asked) $first $formals
             (absent (judgment $name (condition:values $formals))) $rest)))
        ((condition:comparison $sign $sort $vars)
         (let* (($types (LCons $sort (LCons $sort LNil))) ($formals2 (gslt:conversion-formals $types 0 LNil))
                ((LCons $l (LCons $r LNil)) (condition:values $formals2)))
           (condition:judgment (origin (condition:comparison $sign) judgment (condition:sort-origin $items $sort)) (condition:name $asked)
             (if (== $vars LNil) (PortTelescope LNil $types) (scheme $vars $types)) $formals2 (proving $sign $sort $sort $l $r) $rest)))))))
(= (condition:judgment (origin $instance $kind $known) $name $ports $formals $premise $rest)
   (LCons (item (origin $instance judgment $known) (lbl judgment $name) (djudgment $name $ports (gslt:length $formals) ordinary))
     (LCons (item (origin $instance inference $known) (lbl inference $name)
              (dinference $name (condition:context $ports $formals) (LCons $premise LNil) (judgment $name (condition:values $formals))))
       $rest)))
(= (condition:formals (scheme $vars $types)) (gslt:conversion-formals $types 0 LNil))
(= (condition:formals (PortTelescope LNil $types)) (gslt:conversion-formals $types 0 LNil))
(= (condition:formals (PortTelescope (LCons $x $xs) $types)) (gslt:telescope-context (LCons $x $xs) $types))
(= (condition:context (scheme $vars $types) $formals) (scheme $vars $formals))
(= (condition:context (PortTelescope $names $types) $formals) $formals)
(= (condition:values LNil) LNil)
(= (condition:values (LCons ($name $type) $rest)) (LCons (fvar $name) (condition:values $rest)))
; An extension can give a sort another name, and the comparison at it stays the same one.
(= (condition:sort-origin $items $sort)
   (case $sort
     (((tbase $name) (case (condition:declaration sort $name $items) (((some (item $origin $label $body)) $origin) ($none $name))))
      ((tcoll $kind $element) (tcoll $kind (condition:sort-origin $items $element)))
      ((tarrow $domain $result) (tarrow (condition:sort-origin $items $domain) (condition:sort-origin $items $result)))
      ((tfamily $head $sorts)
       (tfamily (condition:sort-origin $items (tbase $head)) (condition:sort-origins $items $sorts)))
      ($other $other))))
(= (condition:sort-origins $items LNil) LNil)
(= (condition:sort-origins $items (LCons $sort $sorts))
   (LCons (condition:sort-origin $items $sort) (condition:sort-origins $items $sorts)))

(= (condition:port-count (scheme $vars $types)) (gslt:length $types))
(= (condition:port-count (PortTelescope $names $types)) (gslt:length $types))
; The later ports of a dependent judgment refer to the values of
; earlier ones. Check the same instance that the compiler will call.
(= (condition:port-types (scheme $vars $types) $args) $types)
(= (condition:port-types (PortTelescope $names $types) $args)
   (let $tel (PortTelescope $names $types)
     (gslt:port-instance $tel (gslt:port-patterns $tel $args))))
(= (condition:port-poly-vars (scheme $vars $types)) $vars)
(= (condition:port-poly-vars (PortTelescope $names $types)) LNil)
(= (condition:context-poly-vars $ctx)
   (case $ctx
     (((scheme $vars $_formals) $vars)
      ($_ LNil))))

(= (condition:find-term $name LNil) none)
(= (condition:find-term $name (LCons (item $o $l $body) $rest))
   (case $body
     (((dterm (grule $n $rs $ps $a $r))
       (if (== $n $name) (some (grule $n $rs $ps $a $r)) (condition:find-term $name $rest)))
      ($_ (condition:find-term $name $rest)))))

(= (condition:param-types LNil) LNil)
(= (condition:param-types (LCons $p $ps))
   (LCons (case $p (((psimple $_n $t) $t) ((pabs $_b $_n $t) $t) ((pmulti $_b $_n $t) $t)))
          (condition:param-types $ps)))

(= (condition:nth-sort $i LNil) none)
(= (condition:nth-sort $i (LCons $s $ss))
   (if (== $i 0) (some $s) (condition:nth-sort (- $i 1) $ss)))

; A sort with arguments can equal another one by the equations of the
; theory, and that of a bound name has to be lifted before it is compared.
; The check of the formed theory does both. Here such a sort fits any other.
(= (condition:has-arguments $sort)
   (case $sort
     (((tbase $name) (== (get-metatype $name) Expression))
      ((tfamily $_name $_args) True)
      ((tpi $_name $_domain $_result) True)
      ($_ False))))
(= (condition:sort-compat $poly $actual $expected)
   (if (or (condition:has-arguments $actual) (condition:has-arguments $expected)) True
       (case ($actual $expected)
         ((((tbase $s1) (tbase $s2))
           (if (or (gslt:member $s1 $poly) (gslt:member $s2 $poly)) True (== $s1 $s2)))
          (((tbase $s1) $_e) (gslt:member $s1 $poly))
          (($_a (tbase $s2)) (gslt:member $s2 $poly))
          (((tcoll $k1 $e1) (tcoll $k2 $e2))
           (if (== $k1 $k2) (condition:sort-compat $poly $e1 $e2) False))
          (((tarrow $a1 $b1) (tarrow $a2 $b2))
           (if (condition:sort-compat $poly $a1 $a2) (condition:sort-compat $poly $b1 $b2) False))
          (((tmulti $a1) (tmulti $a2)) (condition:sort-compat $poly $a1 $a2))
          ($_ (== (Key $actual) (Key $expected)))))))

(= (condition:check-term-sort $items $env $bsorts $poly $expected $term)
   (if (condition:has-arguments $expected) ok (condition:check-term $items $env $bsorts $poly $expected $term)))
(= (condition:check-term $items $env $bsorts $poly $expected $term)
   (case $term
     (((fvar $v)
       (case (gslt:lookup-type $env $v)
         (((some $actual) (if (condition:sort-compat $poly $actual $expected) ok (mismatch $actual)))
          (none
           (case (condition:find-term $v $items)
             (((some (grule $v $rs LNil $a $r))
               (condition:check-term-sort $items $env $bsorts $poly $expected (apply $v LNil)))
              ((some (grule $_n2 $_rs2 (LCons $_p $_ps) $_a2 $_r2))
               (arity-mismatch (LCons $_p $_ps) LNil))
              (none (unknown-ctor $v))))))))
      ((bvar $i)
       (case (condition:nth-sort $i $bsorts)
         (((some $actual) (if (condition:sort-compat $poly $actual $expected) ok (mismatch $actual)))
          (none ok))))
      ((apply invoke $args) ok)
      ((apply $c $args)
       (case (condition:find-term $c $items)
         (((some $op)
           (let* (((LCons $actual LNil) (gslt:categories-at $c $args (LCons $op LNil)))
                  ($params (gslt:occurrence-params $op $args)))
             (if (condition:sort-compat $poly $actual $expected)
                 (condition:check-terms-sort $items $env $bsorts $poly (condition:param-types $params) $args)
                 (mismatch $actual))))
          (none (unknown-ctor $c)))))
      ((lambda $_h $body)
       (case $expected
         (((tarrow $dom $cod) (condition:check-term-sort $items $env (LCons $dom $bsorts) $poly $cod $body))
          ((tbase $s) (if (gslt:member $s $poly) ok (mismatch $expected)))
          ($_ (mismatch $expected)))))
      ((coll $k $elems $rest)
       (case $expected
         (((tcoll $ek $ee)
           (if (== $k $ek)
               (case (condition:check-coll-elems $items $env $bsorts $poly $ee $elems)
                 ((ok (case $rest
                        (((some $rv) (condition:check-term-sort $items $env $bsorts $poly $expected (fvar $rv)))
                         (none ok))))
                  ($bad $bad)))
               (mismatch (tcoll $k $ee))))
          ((tbase $s)
           (if (gslt:member $s $poly) ok (condition:check-operation $items $env $bsorts $poly $expected $term $items)))
          ($_ (condition:check-operation $items $env $bsorts $poly $expected $term $items)))))
      ($_ ok))))

; A constructor whose one parameter is a collection is written as this
; collection. So a literal has the sort of each of them that takes it.
(= (condition:check-operation $items $env $bsorts $poly $expected $term LNil) (mismatch $expected))
(= (condition:check-operation $items $env $bsorts $poly $expected $term (LCons (item $_origin $_label $body) $rest))
   (let $read (case $body
                (((dterm (grule $name $sorts $params $algebra $repr))
                  (if (gslt:uses-bare-collection (grule $name $sorts $params $algebra $repr))
                      (condition:check-term-sort $items $env $bsorts $poly $expected (apply $name (LCons $term LNil)))
                      none))
                 ($_ none)))
     (if (== $read ok) ok (condition:check-operation $items $env $bsorts $poly $expected $term $rest))))

(= (condition:check-coll-elems $items $env $bsorts $poly $ee LNil) ok)
(= (condition:check-coll-elems $items $env $bsorts $poly $ee (LCons $e $es))
   (case (condition:check-term-sort $items $env $bsorts $poly $ee $e)
     ((ok (condition:check-coll-elems $items $env $bsorts $poly $ee $es))
      ($bad $bad))))

(= (condition:check-terms-sort $items $env $bsorts $poly $types $args)
   (case ($types $args)
     (((LNil LNil) ok)
      (((LCons $t $ts) (LCons $a $as))
       (case (condition:check-term-sort $items $env $bsorts $poly $t $a)
         ((ok (condition:check-terms-sort $items $env $bsorts $poly $ts $as))
          ($bad $bad))))
      ($_ (arity-mismatch $types $args)))))

(= (condition:check-judgment-call $items $asking $env $bsorts $poly $j $args)
   (case (condition:declaration judgment $j $items)
     (((some (item $o $l (djudgment $jn $ports $inputs $obs)))
       (if (not (== (gslt:length $args) (condition:port-count $ports)))
           (gslt:bad "an inference call has the wrong number of arguments" ($asking $j))
           (let $pvars (gslt:append $poly (condition:port-poly-vars $ports))
             (case (condition:check-terms-sort $items $env $bsorts $pvars (condition:port-types $ports $args) $args)
               ((ok none)
                ((unknown-ctor $c) (gslt:bad "unknown constructor in judgment premise" ($asking $c)))
                ((arity-mismatch $_1 $_2) (gslt:bad "wrong constructor arity in judgment premise" ($asking $j)))
                ((mismatch $actual) (gslt:bad "a judgment argument has the wrong sort" ($asking $j))))))))
      ($none none))))

(= (condition:wrong-search $items LNil) none)
(= (condition:wrong-search $items (LCons (item $origin $label $body) $rest))
   (case $body
     (((dinference $name $context $premises $goal)
       (case (condition:wrong-search-list $items $name (undeclared:formals $context) LNil (condition:context-poly-vars $context) $premises)
         ((none (condition:wrong-search $items $rest)) ($bad $bad))))
      ($other (condition:wrong-search $items $rest)))))
(= (condition:wrong-search-list $items $asking $formals $bsorts $poly LNil) none)
(= (condition:wrong-search-list $items $asking $formals $bsorts $poly (LCons $p $ps))
   (case (condition:wrong-search-one $items $asking $formals $bsorts $poly $p)
     ((none (condition:wrong-search-list $items $asking $formals $bsorts $poly $ps)) ($bad $bad))))
(= (condition:wrong-search-one $items $asking $formals $bsorts $poly $p)
   (case $p
     (((opening $z $type $body) (condition:wrong-search-list $items $asking $formals (LCons $type $bsorts) $poly $body))
      ((assuming $fact $body2)
       (let $fbad (case $fact
                    (((judgment $fj $fargs) (condition:check-judgment-call $items $asking $formals $bsorts $poly $fj $fargs))
                     ($_ none)))
         (case $fbad
           ((none (condition:wrong-search-list $items $asking $formals $bsorts $poly $body2))
            ($bad $bad)))))
      ((onceof (judgment $j $args))
       (case (condition:declaration judgment $j $items)
         (((some (item $o $l (djudgment $jn $ports $inputs $obs)))
           (if (not (== (gslt:length $args) (condition:port-count $ports)))
               (gslt:bad "once expects all inputs and outputs of its judgment" ($asking $j))
               (let $pvars (gslt:append $poly (condition:port-poly-vars $ports))
                 (case (condition:check-terms-sort $items $formals $bsorts $pvars (condition:port-types $ports $args) $args)
                   ((ok none)
                    ((unknown-ctor $c) (gslt:bad "unknown constructor in once premise" ($asking $c)))
                    ((arity-mismatch $_1 $_2) (gslt:bad "wrong constructor arity in once premise" ($asking $j)))
                    ((mismatch $actual) (gslt:bad "a judgment argument has the wrong sort" ($asking $j))))))))
          ($none (gslt:bad "once asks an undeclared judgment" ($asking $j))))))
      ((collecting $xs $x (judgment $j $args))
       (case (condition:declaration judgment $j $items)
         (((some (item $o $l (djudgment $jn $ports $inputs $obs)))
           (if (not (== (gslt:length $args) (condition:port-count $ports)))
               (gslt:bad "collect expects all inputs and outputs of its judgment" ($asking $j))
               (if (== $xs $x)
                   (gslt:bad "collect needs distinct collection and element names" ($asking $x))
                   (if (not (gslt:member $x (gslt:names-list $args)))
                       (gslt:bad "the element variable of collect must occur in its judgment" ($asking $x))
                       (case (gslt:lookup-type $formals $xs)
                         (((some (tcoll bag $elem))
                           (let $pvars (gslt:append $poly (condition:port-poly-vars $ports))
                             (case (condition:check-terms-sort $items (LCons ($x $elem) $formals) $bsorts $pvars (condition:port-types $ports $args) $args)
                               ((ok none)
                                ((unknown-ctor $c) (gslt:bad "unknown constructor in collect premise" ($asking $c)))
                                ((arity-mismatch $_1 $_2) (gslt:bad "wrong constructor arity in collect premise" ($asking $j)))
                                ((mismatch $actual) (gslt:bad "collect bag element sort disagrees with judgment" ($asking $xs)))))))
                          ((some $wrong) (gslt:bad "collect requires a HashBag variable" ($asking $xs)))
                          (none (gslt:bad "undeclared collection in collect" ($asking $xs)))))))))
          ($none (gslt:bad "collect asks an undeclared judgment" ($asking $j))))))
      ($other none))))

; Alpha-normalize any local `collect` element binder that shadows an outer
; inference formal or an enclosing `fresh` binder, keeping all de Bruijn
; `(bvar i)` indices intact so elaboration and lowering preserve lexical scope.
(= (condition:fresh-name $base $used $n)
   (let $cand (str:concat $base (str:concat "__" (repr $n)))
     (if (gslt:member $cand $used) (condition:fresh-name $base $used (+ $n 1)) $cand)))

(= (condition:rename-fvar $old $new $term)
   (case $term
     (((fvar $v) (if (== $v $old) (fvar $new) (fvar $v)))
      ((bvar $i) (bvar $i))
      ((apply $c $args) (apply $c (condition:rename-fvars $old $new $args)))
      ((lambda $h $body) (lambda $h (condition:rename-fvar $old $new $body)))
      ((mlambda $k $hs $body) (mlambda $k $hs (condition:rename-fvar $old $new $body)))
      ((subst $b $a) (subst (condition:rename-fvar $old $new $b) (condition:rename-fvar $old $new $a)))
      ((coll $k $es $rest)
       (coll $k (condition:rename-fvars $old $new $es)
         (case $rest (((some $r) (some (if (== $r $old) $new $r))) (none none)))))
      ($other $other))))
(= (condition:rename-fvars $old $new LNil) LNil)
(= (condition:rename-fvars $old $new (LCons $t $ts))
   (LCons (condition:rename-fvar $old $new $t) (condition:rename-fvars $old $new $ts)))

(= (condition:rename-call $old $new $call)
   (case $call
     (((judgment $j $args) (judgment $j (condition:rename-fvars $old $new $args)))
      ($other $other))))

(= (condition:opening-names LNil) LNil)
(= (condition:opening-names (LCons $p $ps))
   (let $more (condition:opening-names $ps)
     (case $p
       (((opening $z $_t $body) (LCons $z (gslt:append (condition:opening-names $body) $more)))
        ((assuming $_f $body2) (gslt:append (condition:opening-names $body2) $more))
        ($_ $more)))))

(= (condition:alpha-prems $outer $used LNil) (AlphaRes LNil $used))
(= (condition:alpha-prems $outer $used (LCons $p $ps))
   (let* (((AlphaRes $p2 $u1) (condition:alpha-prem $outer $used $p))
          ((AlphaRes $ps2 $u2) (condition:alpha-prems $outer $u1 $ps)))
     (AlphaRes (LCons $p2 $ps2) $u2)))

(= (condition:alpha-prem $outer $used $p)
   (case $p
     (((opening $z $type $body)
       (let (AlphaRes $body2 $u1) (condition:alpha-prems (LCons $z $outer) (LCons $z $used) $body)
         (AlphaRes (opening $z $type $body2) $u1)))
      ((assuming $fact $body2)
       (let (AlphaRes $body3 $u1) (condition:alpha-prems $outer $used $body2)
         (AlphaRes (assuming $fact $body3) $u1)))
      ((collecting $xs $x $call)
       (if (gslt:member $x $outer)
           (let $fresh (condition:fresh-name $x $used 1)
             (AlphaRes (collecting $xs $fresh (condition:rename-call $x $fresh $call)) (LCons $fresh $used)))
           (AlphaRes (collecting $xs $x $call) (LCons $x $used))))
      ($other (AlphaRes $other $used)))))

(= (condition:alpha-items LNil) LNil)
(= (condition:alpha-items (LCons (item $origin $label $body) $rest))
   (LCons (item $origin $label
            (case $body
              (((dinference $name $context $premises $goal)
                (let* (($outer (gslt:context-names (undeclared:formals $context)))
                       ($used (gslt:append $outer (gslt:append (condition:opening-names $premises)
                                (undeclared:premise-names (gslt:append $premises (LCons $goal LNil))))))
                       ((AlphaRes $premises2 $_u) (condition:alpha-prems $outer $used $premises)))
                  (dinference $name $context $premises2 $goal)))
               ($other $other))))
          (condition:alpha-items $rest)))

; The items of a theory whose rewrites and equations only ask judgments, (Ok ITEMS), or what is wrong
(= (condition:declare $items)
   (case (condition:wrong-search $items $items)
     ((none
       (let $norm (condition:alpha-items $items)
         (let (Asked $calls $asked) (condition:items $norm)
           (if (and (== $calls LNil) (== $asked LNil)) (Ok $norm)
               (case (condition:wrong $norm $norm)
                 ((none (Ok (gslt:append (condition:judgments $norm (gslt:dedup $asked)) (condition:rewritten $norm))))
                  ($bad $bad)))))))
      ($bad2 $bad2))))
